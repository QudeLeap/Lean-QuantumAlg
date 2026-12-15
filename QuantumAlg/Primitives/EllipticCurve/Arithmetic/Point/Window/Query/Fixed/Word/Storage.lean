/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Pool
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Storage

/-! # Query syntax and peak storage under sequential reuse of the two temporary banks -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {extra lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

lemma query_size (ok : WordPhase.affordable extra lowWidth highRemaining = true) :
    (query (services := services) p bank wires roles different results separate body).size ≤
      (extra + 3) + 3 + fixedPartSize (extra + 3) lowWidth highRemaining p.height + body.size := by
  have smaller : (restore (services := services) p bank wires roles different).size ≤
      (FixedInsertion.restore (services := services) p bank wires roles different).size :=
    WordPhase.scope_size_le _ _ _ _ _ _ _ _ _ ok
  refine le_trans ?_ (scoped_size_le (services := services) p bank wires roles different
    results separate body)
  unfold query withTail scopedCircuit unlookup reset
  simp only [Circuit.circuit_seq_size, Circuit.circuit_embed_size]
  omega

private lemma copy_count (width : Nat) (axis : SpaceAxis .quantum) :
    SpacePool.count axis ((copyShapes width).map SpacePool.ofShape).sum =
      width * SpacePool.count axis (SpacePool.ofShape .bit) := by
  rw [copyShapes, List.ofFn_const, List.map_replicate, List.sum_replicate]
  change (width • (SpacePool.ofShape .bit : SpacePool .quantum)) axis = _
  rw [Pi.smul_apply, nsmul_eq_mul]
  rfl

private lemma scratch_count (extra : Nat) (axis : SpaceAxis .quantum) :
    SpacePool.count axis (WordPhase.scratchSpace extra) =
      (passes extra + 3) *
        SpacePool.count axis (SpacePool.ofShape (.unsignedWord (extra + 3))) := by
  unfold WordPhase.scratchSpace Workspace.shapes Workspace.shape
  rw [List.ofFn_const, List.map_replicate, List.sum_replicate]
  change ((passes extra + 3) •
    (SpacePool.ofShape (.unsignedWord (extra + 3)) : SpacePool .quantum)) axis = _
  rw [Pi.smul_apply, nsmul_eq_mul]
  rfl

lemma scratch_classical (extra : Nat) :
    SpacePool.count .classicalBits (WordPhase.scratchSpace extra) =
      (passes extra + 3) * (extra + 3) := by
  rw [scratch_count, SpacePool.count_classicalBits_ofShape]
  rfl

lemma scratch_quantum (extra : Nat) (dimension : ℕ+) :
    SpacePool.count (.quantumSystems dimension) (WordPhase.scratchSpace extra) = 0 := by
  rw [scratch_count, SpacePool.count_quantumSystems_ofShape, Nat.mul_zero]

private lemma copies_le :
    ((copyShapes (extra + 3)).map (SpacePool.ofShape (kind := .quantum))).sum ≤
      WordPhase.scratchSpace extra := by
  apply SpacePool.le_iff_count.mpr
  intro axis
  rw [copy_count]
  cases axis with
  | classicalBits =>
    rw [scratch_classical, SpacePool.count_classicalBits_ofShape]
    change (extra + 3) * 1 ≤ _
    rw [Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | quantumSystems dim =>
    rw [scratch_quantum, SpacePool.count_quantumSystems_ofShape, Nat.mul_zero]

lemma query_peak (path : (query (services := services) p bank wires roles different
    results separate body).Path) :
    (query p bank wires roles different results separate body).peakResidentSpace path ≤
      (WordPhase.scratchSpace extra) + ctx.residentSpace := by
  have tail := WordPhase.scope_peak (services := services) p.frame p.physical p.sameWires
    (lowTarget p bank wires) (ExistingBits.cells _ p.parity roles)
    (ExistingBits.cells_distinct _ p.parity roles different)
    (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source) path.2.2.2
  exact reuse p bank wires results separate body (restore p bank wires roles different)
    path (WordPhase.scratchSpace extra) copies_le tail

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
