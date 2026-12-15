module
import all QuantumAlg.Core.Execution.Composition.ResourcePool
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Base.Depth.WeightedCost

/-! # Complete native resources of the actual paid prefix and its one prepared Window bank.

The original comparison, scan, sampler, scalar multiplication and tables keep their full
native envelope. Every actual prepared system, copied coordinate bit and selected X gate
is then charged on that same complete Factory path. No classical-only weight hides events.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared
open Execution EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section

lemma actual_code_resourcePool_bound
    (base : RuntimeCtx .quantum) (width scalarWidth baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape width scalarWidth))
    (path : (code base width scalarWidth baseCount empty services input).Path) :
    ∃ selected ≤ width + width,
      (code base width scalarWidth baseCount empty services input).resourcePool path ≤
        SmallOrder.Preparation.envelope (StoredWordInput.model services)
          width scalarWidth baseCount +
        ((encoding width).width • ResourcePool.singleton
          (model := StoredWordInput.model services) (.preparation (2 : ℕ+)) +
        ((width + width) • ResourcePool.singleton
          (model := StoredWordInput.model services) (.classicalOperation (.bit .copy)) +
        selected • ResourcePool.singleton
          (model := StoredWordInput.model services) (.gate .singleQubit))) := by
  obtain ⟨selected, bounded, loaded⟩ :=
    loader_resourcePool base width scalarWidth baseCount empty services path.2.2
  have first := SmallOrder.Preparation.code_pool_le
    (model := StoredWordInput.model services) baseCount input path.1
  have composed := ResourcePool.ofList_preparation_tail_bound
    (model := StoredWordInput.model services)
    ((SmallOrder.Preparation.code (model := StoredWordInput.model services)
      baseCount input).eventTrace path.1)
    ((loader base width scalarWidth baseCount empty services).eventTrace path.2.2)
    (SmallOrder.Preparation.envelope (StoredWordInput.model services)
      width scalarWidth baseCount)
    (encoding width).width (width + width) selected
    (.preparation (2 : ℕ+)) (.classicalOperation (.bit .copy)) (.gate .singleQubit)
    first loaded
  refine ⟨selected, bounded, ?_⟩
  rw [Circuit.resourcePool, code_events]
  exact composed

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Fixed-capacity native allowance and actual total duration work of the complete Factory.

The allowance depends only on capacities and the selected native model. The total work sums
all actual preparation, copy and gate occurrences, including work inside parallel schedules.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared
open Execution EncodedBit ClassicalRoutines.EllipticCurve
noncomputable section

lemma actual_code_resourcePool_fixed_bound
    (base : RuntimeCtx .quantum) (width scalarWidth baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape width scalarWidth))
    (path : (code base width scalarWidth baseCount empty services input).Path) :
    (code base width scalarWidth baseCount empty services input).resourcePool path ≤
      SmallOrder.Preparation.envelope (StoredWordInput.model services)
        width scalarWidth baseCount +
      ((encoding width).width • ResourcePool.singleton
        (model := StoredWordInput.model services) (.preparation (2 : ℕ+)) +
      ((width + width) • ResourcePool.singleton
        (model := StoredWordInput.model services) (.classicalOperation (.bit .copy)) +
      (width + width) • ResourcePool.singleton
        (model := StoredWordInput.model services) (.gate .singleQubit))) := by
  obtain ⟨selected, bounded, pooled⟩ := actual_code_resourcePool_bound base width scalarWidth
    baseCount empty services input path
  exact ResourcePool.fixed_gate_allowance_bound
    (model := StoredWordInput.model services)
    ((code base width scalarWidth baseCount empty services input).resourcePool path)
    (SmallOrder.Preparation.envelope (StoredWordInput.model services)
      width scalarWidth baseCount)
    (encoding width).width (width + width) selected (width + width)
    (.preparation (2 : ℕ+)) (.classicalOperation (.bit .copy)) (.gate .singleQubit)
    pooled bounded

lemma actual_code_totalWork_bound
    (base : RuntimeCtx .quantum) (width scalarWidth baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape width scalarWidth))
    (duration : Resource.Event (StoredWordInput.model services) → Nat)
    (path : (code base width scalarWidth baseCount empty services input).Path) :
    DepthExpr.costEval duration
      ((code base width scalarWidth baseCount empty services input).eventDepth path) ≤
      ResourcePool.weightedCount duration
        (SmallOrder.Preparation.envelope (StoredWordInput.model services)
          width scalarWidth baseCount) +
      ((encoding width).width * duration (.preparation (2 : ℕ+)) +
      ((width + width) * duration (.classicalOperation (.bit .copy)) +
        (width + width) * duration (.gate .singleQubit))) := by
  have fixed := actual_code_resourcePool_fixed_bound base width scalarWidth baseCount
    empty services input path
  have total :=
    (Circuit.eventDepth_weightedCost_eq
      (code base width scalarWidth baseCount empty services input) duration path).trans_le
        (ResourcePool.weightedCount_mono duration fixed)
  simpa only [ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_singleton, Nat.one_mul] using total

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
