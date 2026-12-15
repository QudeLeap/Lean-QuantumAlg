module
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Core.Execution.Instrument.Execution

/-! # Complete independent matrix families at the actual identity placement -/

namespace QuantumAlg.Execution.Instrument.CQ
noncomputable section

def identityEmbedBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool} (body : Circuit model ctx ctx false) (Reference : Register)
    {History : Type}
    (blocks : (Store ctx × (model.HiddenState × (History × body.Path))) →
      HilbertOperator (ctx.register.prod Reference)) :
    (Store ctx × (model.HiddenState ×
      (History × (Circuit.embed (allowAllocation := allowAllocation)
        (ContextEmbedding.identity ctx) body).Path))) →
      HilbertOperator (ctx.register.prod Reference) := blocks

lemma execute_blocks_identity_embed {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool} (body : Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (blocks : (Store ctx × (model.HiddenState × (History × body.Path))) →
      HilbertOperator (ctx.register.prod Reference))
    (actual : (fun result => ((body.execute environment Reference state).block result).matrix) =
      blocks) :
    (fun result =>
      (((Circuit.embed (allowAllocation := allowAllocation)
        (ContextEmbedding.identity ctx) body).execute environment Reference state).block
          result).matrix) = identityEmbedBlocks body Reference blocks := by
  have execution := Circuit.execute_identity_embed (allowAllocation := allowAllocation)
    body environment Reference state
  exact (congrArg (fun result => fun returned => (result.block returned).matrix)
    execution).trans actual

end
end QuantumAlg.Execution.Instrument.CQ
