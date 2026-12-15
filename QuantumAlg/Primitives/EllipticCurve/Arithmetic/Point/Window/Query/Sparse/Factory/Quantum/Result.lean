module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Result
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Quantum.Support
import all QuantumAlg.Core.Base.Model

/-! # Quantum read support on the actual complete output State of a runtime builder -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source.RuntimeBuilderSource

lemma result_observed_support {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History] {width window : Nat}
    (source : RuntimeBuilderSource services ctx Reference History width window)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    {shape : CShape} (observed : CInputRef ctx shape)
    (free : ∀ key ∈ source.table.outputKeys, key ∉ observed.storageKeys)
    (allowed : CShape.Value shape → ctx.register.Index → Prop)
    (supported : ∀ entry basis reference, ¬ allowed (entry.1.read observed) basis →
      (source.state.block entry).matrix (basis, reference) (basis, reference) = 0) :
    ∀ returned basis reference, ¬ allowed (returned.1.read observed) basis →
      (source.result.block returned).matrix (basis, reference) (basis, reference) = 0 := by
  rename_i historyFinite
  dsimp only [result]
  with_reducible_and_instances
    exact @TableFrame.runtimeBuilder_observed_support services AlgorithmGate.model
      OracleModel.empty BitWord.model inferInstance ctx width window source.table spec
      source.environment Reference History historyFinite source.state shape observed
      free allowed supported

end Query.Sparse.Source.RuntimeBuilderSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
