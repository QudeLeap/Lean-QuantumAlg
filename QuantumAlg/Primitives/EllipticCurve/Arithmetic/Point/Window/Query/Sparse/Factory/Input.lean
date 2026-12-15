module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Division
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Support

/-! # Actual paid Factory input domain and complete returned-store basis support -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Factory

lemma raw_offset_domain (base : RuntimeCtx .quantum)
    (capacity scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (returned : Store (Window.Factory.Prepared.context base capacity scalarWidth baseCount empty) ×
      (services.HiddenState × (History ×
        (Window.Factory.Prepared.code base capacity scalarWidth baseCount empty
          services input).Path)))
    (positive : 0 < (((Window.Factory.Prepared.code base capacity scalarWidth baseCount empty
      services input).execute environment Reference state).block returned).mass) :
    Window.Source.rawOffsetDomain witness
      (returned.1.read (Window.Factory.Prepared.offsetRead
        base capacity scalarWidth baseCount empty)) := by
  obtain ⟨scalar, lower, upper, fitted, raw⟩ := Division.factory_original_offset
    base capacity scalarWidth baseCount empty services witness input environment Reference state
    validInput large returned positive
  exact ⟨scalar, lower, upper, fitted, raw⟩

lemma loaded_blank (base : RuntimeCtx .quantum)
    (capacity scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (store : Store (Window.Factory.Prepared.context base capacity scalarWidth baseCount empty)) :
    Window.Factory.Prepared.label base capacity scalarWidth baseCount empty store =
      Window.Source.originalOffsetBlank (store.read
        (Window.Factory.Prepared.offsetRead base capacity scalarWidth baseCount empty)) := by
  have xRef : Window.Factory.Prepared.xRead base capacity scalarWidth baseCount empty =
      (Window.Factory.Prepared.transport base capacity scalarWidth baseCount empty).liftInput
        (Window.Factory.Prepared.sourceX base capacity scalarWidth baseCount) :=
    (Window.Factory.Prepared.transport_input base capacity scalarWidth baseCount empty _).symm
  have yRef : Window.Factory.Prepared.yRead base capacity scalarWidth baseCount empty =
      (Window.Factory.Prepared.transport base capacity scalarWidth baseCount empty).liftInput
        (Window.Factory.Prepared.sourceY base capacity scalarWidth baseCount) :=
    (Window.Factory.Prepared.transport_input base capacity scalarWidth baseCount empty _).symm
  have xProjected : Window.Factory.Prepared.xRead base capacity scalarWidth baseCount empty =
      .first (.second (Window.Factory.Prepared.offsetRead
        base capacity scalarWidth baseCount empty)) := xRef.trans rfl
  have yProjected : Window.Factory.Prepared.yRead base capacity scalarWidth baseCount empty =
      .second (.second (Window.Factory.Prepared.offsetRead
        base capacity scalarWidth baseCount empty)) := yRef.trans rfl
  unfold Window.Factory.Prepared.label Window.Source.originalOffsetBlank
  rw [xProjected, yProjected]
  rfl

lemma supported_blank (base : RuntimeCtx .quantum)
    (capacity scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Raw capacity) (reference : Reference.Index)
    (nonzero : (((Window.Factory.Prepared.code base capacity scalarWidth baseCount empty
      services input).execute environment Reference state).block returned).matrix
        (Window.Factory.Prepared.basis base capacity scalarWidth baseCount empty value, reference)
        (Window.Factory.Prepared.basis base capacity scalarWidth baseCount empty value, reference) ≠
          0) :
    value = Window.Source.originalOffsetBlank (returned.1.read
      (Window.Factory.Prepared.offsetRead base capacity scalarWidth baseCount empty)) := by
  exact (Window.Factory.Prepared.code_supported_label base capacity scalarWidth baseCount empty
    services input environment Reference state returned value reference nonzero).trans
      (loaded_blank base capacity scalarWidth baseCount empty returned.1)

end Query.Sparse.Factory
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
