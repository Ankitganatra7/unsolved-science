import LeanExport.Basic

open Lean

-- The extra constants required by `lake comparator` for prebuilt exports.
-- These come from Lake.Check.primitiveTargets and builtinTargets in Lean 4.36.
private def comparatorRoots : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod,
   ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
   ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
   ``optParam, ``autoParam, ``semiOutParam, ``outParam,
   ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``propext, ``Classical.choice, ``Quot.sound]

def main (args : List String) : IO Unit := do
  let [moduleName, mode, moduleDir] := args | throw (IO.userError "Expected a module, export mode and directory")
  initSearchPath (← findSysroot)
  let mod := moduleName.toName
  -- Resolve dependencies from the toolchain and formal cache. Only the named
  -- module's artifact parts may come from the writable compilation directory.
  let olean := System.FilePath.mk moduleDir / (moduleName ++ ".olean")
  let parts ← #[olean, olean.addExtension "server", olean.addExtension "private"].filterM (·.pathExists)
  let artifacts := ({} : NameMap ImportArtifacts).insert mod (.ofArrays #[parts])
  let env ← importModules #[{module := mod}] {} (arts := artifacts)
  let some idx := env.getModuleIdx? mod | throw (IO.userError s!"Missing module {mod}")
  let decls := env.header.moduleData[idx]!.constNames.toList
  if mode == "challenge" then
    unless decls.contains `solution && (env.find? `solution).any (· matches .thmInfo _) do
      throw (IO.userError "Reference must declare the top-level theorem 'solution'")
  -- Lake checks axioms referenced by declarations. Also reject unused axioms
  -- introduced by this module, which the previous audit checked directly.
  for decl in decls do
    if let some (.axiomInfo _) := env.find? decl then
      throw (IO.userError s!"Axiom '{decl}' is not permitted in {mod}")
  -- Start from this module's declarations so unrelated imported axioms do not enter the export.
  let roots := if mode == "audit" then decls else decls ++ comparatorRoots
  LeanExport.dumpEnv env (some roots)
  IO.eprintln s!"Exported {decls.length} declarations"
