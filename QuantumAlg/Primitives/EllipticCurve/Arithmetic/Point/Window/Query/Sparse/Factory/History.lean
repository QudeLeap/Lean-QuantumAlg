module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Complete Seed/H history association and exact actual full-record block transport -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Sequence

def seedHHistoryEquiv (services : ClassicalOracleModel) (History : Type) :
    (services.HiddenState × ((History × Unit) × Unit)) ≃
      (services.HiddenState × (History × (Unit × Unit))) where
  toFun := fun history =>
    (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))
  invFun := fun history =>
    (history.1, ((history.2.1, history.2.2.1), history.2.2.2))
  left_inv := by
    rintro ⟨hidden, ⟨⟨history, first⟩, second⟩⟩
    rfl
  right_inv := by
    rintro ⟨hidden, ⟨history, ⟨first, second⟩⟩⟩
    rfl

def seedHRecordEquiv (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel)
    (History : Type) :
    (Store ctx × (services.HiddenState × ((History × Unit) × Unit))) ≃
      (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) :=
  Equiv.prodCongr (Equiv.refl (Store ctx)) (seedHHistoryEquiv services History)

private lemma equiv_mapped_block {C D : Type} [Fintype C] [Fintype D]
    {R : Register} {decision : DecidableEq D} (state : ExecutionState C R)
    (equivalence : C ≃ D) (record : C) :
    ((@ExecutionState.mapClassical C D _ _ R decision state equivalence).block
      (equivalence record)) = state.block record := by
  classical
  apply DensityOperator.ext
  rw [@ExecutionState.mapClassical_block_matrix C D _ _ decision R state equivalence
    (equivalence record)]
  have sameFiber : ∀ original : C,
      equivalence original = equivalence record ↔ original = record := by
    intro original
    exact ⟨fun same => equivalence.injective same, fun same => congrArg equivalence same⟩
  simp only [sameFiber, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma seedHState_actual_block {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (record : Store ctx × (services.HiddenState × ((History × Unit) × Unit))) :
    ((((Query.Sparse.Seed.code (services := services) physical).seq
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) (digitH physical.sameWires stream width bounded))).execute
      environment Reference state).block (seedHRecordEquiv ctx services History record)) =
      (seedHState physical stream width bounded environment Reference state).block record := by
  rw [seedHState_actual]
  unfold State.mapHistory
  exact equiv_mapped_block
    (seedHState physical stream width bounded environment Reference state)
    (seedHRecordEquiv ctx services History) record


end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
