module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History

/-! # Full Seed/H and division records under the actual child-code association -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
noncomputable section
namespace Query.Sparse.Sequence

def seedHDivisionHistoryEquiv (services : ClassicalOracleModel) (History Tail : Type) :
    services.HiddenState × ((History × (Unit × Unit)) × Tail) ≃
      services.HiddenState × (History × (Unit × (Unit × Tail))) :=
  Equiv.prodCongr (Equiv.refl services.HiddenState)
    ((Equiv.prodAssoc History (Unit × Unit) Tail).trans
      (Equiv.prodCongr (Equiv.refl History) (Equiv.prodAssoc Unit Unit Tail)))

def seedHDivisionRecordEquiv (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel)
    (History Tail : Type) :
    Store ctx × (services.HiddenState × ((History × (Unit × Unit)) × Tail)) ≃
      Store ctx × (services.HiddenState × (History × (Unit × (Unit × Tail)))) :=
  Equiv.prodCongr (Equiv.refl (Store ctx)) (seedHDivisionHistoryEquiv services History Tail)

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
