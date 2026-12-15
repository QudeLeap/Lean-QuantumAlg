module
import all
  QuantumAlg.Core.Execution.Instrument.Native
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Seed
import all
  QuantumAlg.Core.Base.State.Density.Diagonal

/-! # The actual once-applied Seed/H state and its complete live source coordinates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Sequence

def seedHReferenceOperator {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor ((digitH physical.sameWires stream width bounded).matrix environment)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
    (UnitaryOperator.prodTensor ((Query.Sparse.Seed.native physical).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Sequence

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))

def seedHState :=
  Instrument.CQ.nativeState (services := services) (operations := BitWord.model)
    (digitH physical.sameWires stream width bounded) environment Reference
    (Instrument.CQ.nativeState (services := services) (operations := BitWord.model)
      (Query.Sparse.Seed.native physical) environment Reference state)

lemma seedHState_block_matrix (record : Store ctx × (services.HiddenState × History)) :
    ((seedHState physical stream width bounded environment Reference state).block
      (record.1, (record.2.1, ((record.2.2, ()), ())))).matrix =
      seedHReferenceOperator physical stream width bounded environment.quantum Reference *
        (state.block record).matrix *
        (seedHReferenceOperator physical stream width bounded environment.quantum
          Reference).conjTranspose := by
  simpa only [seedHState, seedHReferenceOperator] using
    (Instrument.CQ.nativeState_two_block_matrix (services := services) (operations := BitWord.model)
      (Query.Sparse.Seed.native physical)
      (digitH physical.sameWires stream width bounded) environment Reference state record)

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Sequence

private lemma density_conjugation_diagonal_on_supported_basis {System Reference : Register}
    (state : DensityOperator (System.prod Reference))
    (operator : HilbertOperator (System.prod Reference))
    (initial : System.Index)
    (supported : ∀ basis reference, basis ≠ initial →
      state.matrix (basis, reference) (basis, reference) = 0)
    (row : (System.prod Reference).Index)
    (nonzero : (operator * state.matrix * operator.conjTranspose) row row ≠ 0) :
    ∃ reference, operator row (initial, reference) ≠ 0 ∧ 0 < state.mass := by
  obtain ⟨⟨basis, reference⟩, live, coefficient⟩ :=
    DensityOperator.conjugation_diagonal_source state operator row nonzero
  have actual : basis = initial := by
    by_contra different
    exact live (supported basis reference different)
  have selected := congrArg (fun b : System.Index => operator row (b, reference)) actual
  exact ⟨reference, selected ▸ coefficient, state.mass_pos_of_diagonal_ne_zero _ live⟩

lemma seedH_reference_entry_of_quantum_support {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (state : DensityOperator (ctx.register.prod Reference)) (initial : Raw capacity)
    (supported : ∀ basis reference, basis ≠ Query.Sparse.Seed.basis physical initial →
      state.matrix (basis, reference) (basis, reference) = 0)
    (row : (ctx.register.prod Reference).Index)
    (nonzero : (seedHReferenceOperator physical stream width bounded environment Reference *
      state.matrix *
      (seedHReferenceOperator physical stream width bounded environment Reference).conjTranspose)
        row row ≠ 0) :
    ∃ reference, seedHReferenceEntry physical stream width bounded environment Reference initial
      reference row ≠ 0 ∧ 0 < state.mass := by
  let operator := seedHReferenceOperator physical stream width bounded environment Reference
  exact density_conjugation_diagonal_on_supported_basis state operator
    (Query.Sparse.Seed.basis physical initial) supported row nonzero

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Sequence

lemma seedHState_actual {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (((Query.Sparse.Seed.code (services := services) physical).seq
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) (digitH physical.sameWires stream width bounded))).execute
      environment Reference state) =
      (seedHState physical stream width bounded environment Reference state).mapHistory
        (fun history => (history.1,
          (history.2.1.1, (history.2.1.2, history.2.2)))) := by
  change (((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
    (allowAllocation := false) (Query.Sparse.Seed.native physical)).seq
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) (digitH physical.sameWires stream width bounded))).execute
      environment Reference state) = _
  rw [Circuit.execute_seq, Instrument.CQ.nativeState_actual, Instrument.CQ.nativeState_actual]
  rfl

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
