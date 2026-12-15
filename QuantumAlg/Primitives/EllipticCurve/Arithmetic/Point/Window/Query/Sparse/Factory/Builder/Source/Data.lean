module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Core.Base.Model
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Source

/-! # A real table, environment and complete incoming state for the same runtime constructor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

namespace RuntimeBuilderSource

variable {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  {Reference : Register} {History : Type} [Fintype History] {width window : Nat}

def ofData (table : TableFrame ctx width (2 ^ window))
    (environment : (Call.Control.model services).Environment)
    (state : State ctx Reference (services.HiddenState × History)) :
    RuntimeBuilderSource services ctx Reference History width window :=
by
  refine @RuntimeBuilderSource.mk services ctx Reference History ‹Fintype History› width window
    table environment ?_
  exact state

def blocks (source : RuntimeBuilderSource services ctx Reference History width window) :
    (Store ctx × (services.HiddenState ×
      (History × (source.table.runtimeCircuit (model := Call.Control.model services)).Path))) →
      DensityOperator (ctx.register.prod Reference) :=
by
  intro returned
  refine @runtimeBuilderBlocks (Call.Control.model services) inferInstance ctx width window
    source.table source.environment Reference History ‹Fintype History› ?_ returned
  exact source.state

lemma blocks_apply (source : RuntimeBuilderSource services ctx Reference History width window)
    (returned : Store ctx × (services.HiddenState ×
      (History × (source.table.runtimeCircuit (model := Call.Control.model services)).Path))) :
    source.blocks returned =
      (((source.table.runtimeCircuit (model := Call.Control.model services)).execute
        source.environment Reference source.state).block returned) :=
by
  rfl

lemma supported_post_domain
    (source : RuntimeBuilderSource services ctx Reference History width window)
    {scalarWidth baseCount : Nat} (witness : Input.Witness width scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (bounded : window ≤ 16) (offset : CInputRef ctx (PointEquality.RawPointShape width))
    (second : Bool) (index : Fin (baseCount + 1))
    (free : ∀ key ∈ source.table.outputKeys, key ∉ offset.storageKeys)
    (inputs : ∀ entry, 0 < (source.state.block entry).mass →
      rawOffsetDomain witness (entry.1.read offset) ∧
        divisionOperandDomain witness.curve (signedRowPoint witness second index)
          (entry.1.read (divisionBuilderOperands source.table))) :
    ∀ returned, 0 < (source.blocks returned).mass →
      divisionPostDomain witness (signedRowPoint witness second index)
        (returned.1.read (divisionPostRead source.table offset)) := by
  exact builder_supported_post_domain (model := Call.Control.model services) witness large bounded
    source.table offset second index free source.environment Reference source.state inputs

end RuntimeBuilderSource
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
