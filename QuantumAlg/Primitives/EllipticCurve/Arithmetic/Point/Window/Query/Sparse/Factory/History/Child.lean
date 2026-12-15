module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History.Division
import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv

/-! # The actual Seed/H child and suffix retain their complete associated histories -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

def withSuffix {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (suffix : Circuit (Call.Control.model services) ctx ctx false) :
    Circuit (Call.Control.model services) ctx ctx false :=
  (Seed.code (services := services) source.physical).seq
    ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (Sequence.digitH source.physical.sameWires source.stream source.width source.bounded)).seq
      suffix)

lemma withSuffix_execute {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (suffix : Circuit (Call.Control.model services) ctx ctx false) :
    (source.withSuffix suffix).execute source.environment Reference source.state =
      (suffix.execute source.environment Reference source.actualState).mapHistory
        (Sequence.seedHDivisionHistoryEquiv services History suffix.Path) := by
  let first := Seed.code (services := services) source.physical
  let second := Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
    (allowAllocation := false)
    (Sequence.digitH source.physical.sameWires source.stream source.width source.bounded)
  have step := Circuit.execute_seq source.environment (first.seq second) suffix source.state
  have reassoc := (Circuit.seqAssocOperationalEquiv first second suffix).symm.execute
    source.environment Reference source.state
  rw [step, State.mapHistory_comp] at reassoc
  simp only [withSuffix, first, second, Circuit.OperationalEquiv.symm,
    Circuit.seqAssocOperationalEquiv, Circuit.seqAssocPath,
    Sequence.seedHDivisionHistoryEquiv, Function.comp_def, Equiv.symm_symm,
    Equiv.prodAssoc, Equiv.prodCongr, Equiv.refl, Equiv.trans,
    Equiv.coe_fn_mk, Prod.map_def, _root_.id, actualState] at reassoc ⊢
  exact reassoc

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
