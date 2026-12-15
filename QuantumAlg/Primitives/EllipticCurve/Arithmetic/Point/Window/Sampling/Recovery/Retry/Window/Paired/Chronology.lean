/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Run

/-! # Both selected round families telescope the original source along literal windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure SelectedSourceHeads {total : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} (Reference : Register)
    (environment : (Call.Control.model services).Environment)
    (code : WindowIndex total → Circuit (Call.Control.model services) ctx ctx true) where
  atIndex (index : WindowIndex total) : SourceHead ctx ((PairedWindowSource total).prod Reference)
    services
  syntax_eq (index : WindowIndex total) : (atIndex index).code = code index
  before_eq (index : WindowIndex total) : (atIndex index).before =
    chronologicalSourceAction total (positionForWindowIndex index).val Reference
  after_eq (index : WindowIndex total) : (atIndex index).after =
    chronologicalSourceAction total ((positionForWindowIndex index).val + 1) Reference
  agrees (index : WindowIndex total) (History : Type) [Fintype History]
      (state : State ctx ((PairedWindowSource total).prod Reference)
        (services.HiddenState × History)) :
    PairedZeroSupport state → (atIndex index).Agrees environment state

private def selected_source_step {total : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register}
    {environment : (Call.Control.model services).Environment}
    {code : WindowIndex total → Circuit (Call.Control.model services) ctx ctx true}
    (heads : SelectedSourceHeads Reference environment code) :
    WindowStepState code ((PairedWindowSource total).prod Reference) := by
  intro index History _ state
  let Head := heads.atIndex index
  let Ref := (PairedWindowSource total).prod Reference
  let Output (child : Circuit (Call.Control.model services) ctx ctx true) :=
    State ctx Ref (services.HiddenState × (History × child.Path))
  exact cast (congrArg Output (heads.syntax_eq index)) (Head.fed History state)

private def selected_source_preparation {total : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} (Reference : Register) (remaining : List (WindowIndex total))
    (History : Type) [Fintype History]
    (state : State ctx ((PairedWindowSource total).prod Reference)
      (services.HiddenState × History)) :=
  state.applyUnitary (fun _ => referenceAction
    (chronologicalSourceAction total (consumedWindows remaining) Reference))

private lemma selected_source_chronological_head {total : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register}
    {environment : (Call.Control.model services).Environment}
    {code : WindowIndex total → Circuit (Call.Control.model services) ctx ctx true}
    (heads : SelectedSourceHeads Reference environment code)
    (index : WindowIndex total) (tail : List (WindowIndex total))
    (History : Type) [Fintype History]
    (state : State ctx ((PairedWindowSource total).prod Reference)
      (services.HiddenState × History))
    (order : ScheduledSuffix (index :: tail)) (zero : PairedZeroSupport state) :
    selected_source_step heads index History
        (selected_source_preparation (services := services) Reference
          (index :: tail) History state) =
      selected_source_preparation (services := services) Reference tail
        (History × (code index).Path)
        (executedWindowStep code environment ((PairedWindowSource total).prod Reference)
          index History state) := by
  let Ref := (PairedWindowSource total).prod Reference
  let result (child : Circuit (Call.Control.model services) ctx ctx true) :=
    State ctx Ref (services.HiddenState × (History × child.Path))
  let move := cast (congrArg result (heads.syntax_eq index))
  obtain ⟨before, after⟩ := prepared_schedule_cut_positions index tail order
  have earlier := (heads.before_eq index).trans
    (congrArg (fun n => chronologicalSourceAction total n Reference) before)
  have later := (heads.after_eq index).trans
    (congrArg (fun n => chronologicalSourceAction total n Reference) after)
  have law := heads.agrees index History state zero
  unfold SourceHead.Agrees at law
  rw [earlier, later] at law
  exact (congrArg move law).trans (prepared_execute_code_cast environment Ref
    (heads.syntax_eq index) state
    (referenceAction (chronologicalSourceAction total (consumedWindows tail) Reference)))

private lemma selected_source_chronology {total : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register}
    {environment : (Call.Control.model services).Environment}
    {code : WindowIndex total → Circuit (Call.Control.model services) ctx ctx true}
    (heads : SelectedSourceHeads Reference environment code)
    (stable : ∀ index, ReferenceSupported (code index) environment)
    (History : Type) [Fintype History]
    (state : State ctx ((PairedWindowSource total).prod Reference)
      (services.HiddenState × History))
    (zero : PairedZeroSupport state) :
    let fed := selected_source_step heads
    let prepare := selected_source_preparation (ctx := ctx) (services := services) Reference
    FedSequenceAgrees code environment ((PairedWindowSource total).prod Reference)
      fed (schedule total) History (prepare (schedule total) History state) state := by
  intro fed prepare
  let Ref := (PairedWindowSource total).prod Reference
  let domain : WindowInputDomain total ctx services Ref := fun _ _ _ current =>
    PairedZeroSupport current
  let invariant (_ : List (WindowIndex total)) (H : Type) [Fintype H]
      (current : State ctx Ref (services.HiddenState × H)) := PairedZeroSupport current
  let allowed (basis : Ref.Index) := basis.1 = (0, 0)
  have live := window_sequence_domain_of_invariant code Ref
    (executedWindowStep code environment Ref) domain invariant
    (fun _ _ _ _ _ clear => clear)
    (fun index _ _ _ current clear => stable index Ref allowed current clear)
    (schedule total) History state zero
  have terminal : chronologicalSourceAction total
      (consumedWindows ([] : List (WindowIndex total))) Reference = 1 :=
    (congrArg (fun source => UnitaryOperator.prodTensor source (1 : UnitaryOperator Reference))
      (remaining_source_terminal total)).trans
        (prod_tensor_two_identities (PairedWindowSource total) Reference)
  exact fed_sequence_preparation code environment Ref fed prepare
    (fun H _ current => fed_window_sequence_nil_of_eq code environment Ref fed H _ current
      (reference_identity_state current _ terminal))
    ScheduledSuffix (fun index remaining order => (scheduled_suffix_cons index remaining order).2.2)
    domain (selected_source_chronological_head heads)
    (schedule total) History state (initial_scheduled_suffix total) live

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
