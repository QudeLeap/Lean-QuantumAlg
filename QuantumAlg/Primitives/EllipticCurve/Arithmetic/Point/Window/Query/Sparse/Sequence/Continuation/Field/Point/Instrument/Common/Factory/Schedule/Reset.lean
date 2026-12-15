module
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Recorded
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Sequence.State

/-! # Actual pre-H reset support for arbitrary complete input states

Every selected wire is zero after the genuine MZ/same-result correction word.
The proof retains every outcome, Store, hidden state, path and external Reference.
No input support, arithmetic domain or absence of bad sectors is assumed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
noncomputable section
namespace Query.Sparse.Source

private lemma actual_window_reset_one_zero
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2)) (index : Fin active)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    QuditShift.WireSupported (ports.wires index) 0
      ((QuditShift.resetCircuit (ports.wires index)
        (QubitReadouts.outputAt _ (ports.qubits index) output)
        (QuditShift.qubitRealizations _ _ (ports.qubits index) .empty)
        BitWord.model services false).execute environment Reference state) := by
  intro result left right refLeft refRight different
  rw [QuditShift.Recorded.block_entry]
  simp only [different, false_and, ite_false, ite_self, Finset.sum_const_zero]

private lemma actual_window_reset_one_preserves
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2)) (index : Fin active)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (focus : Fin ctx.systemCount)
    (supported : QuditShift.WireSupported focus 0 state) :
    QuditShift.WireSupported focus 0
      ((QuditShift.resetCircuit (ports.wires index)
        (QubitReadouts.outputAt _ (ports.qubits index) output)
        (QuditShift.qubitRealizations _ _ (ports.qubits index) .empty)
        BitWord.model services false).execute environment Reference state) := by
  by_cases same : focus = ports.wires index
  · subst focus
    exact actual_window_reset_one_zero ports output index services environment Reference state
  · intro result left right refLeft refRight outside
    rw [QuditShift.Recorded.block_entry]
    apply Finset.sum_eq_zero
    intro record _
    apply Finset.sum_eq_zero
    intro outcome _
    have zero := supported record (Function.update left (ports.wires index) outcome)
      (Function.update right (ports.wires index) outcome) refLeft refRight (by
        simpa only [Function.update_of_ne same] using outside)
    simp only [zero, ite_self]

private lemma actual_window_reset_sequence_supported
    {ctx : RuntimeCtx .quantum} (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) (focus : Fin ctx.systemCount)
    (first second : Circuit (Call.Control.model services) ctx ctx false)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : QuditShift.WireSupported focus 0
      (second.execute environment Reference (first.execute environment Reference state))) :
    QuditShift.WireSupported focus 0 ((first.seq second).execute environment Reference state) := by
  exact Eq.mpr (congrArg (QuditShift.WireSupported focus 0)
    (Circuit.execute_seq (environment := environment) first second state))
    (QuditShift.supported_mapHistory focus 0 _ _ supported)

/-- Actual identity execution preserves zero support with its real unit history path. -/
private lemma actual_window_reset_id_supported
    {ctx : RuntimeCtx .quantum} (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) (focus : Fin ctx.systemCount)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : QuditShift.WireSupported focus 0 state) :
    QuditShift.WireSupported focus 0
      (((Circuit.id (model := Call.Control.model services) (allowAllocation := false) ctx).execute
        environment Reference state)) := by
  exact Eq.mpr (congrArg (QuditShift.WireSupported focus 0)
    ((Circuit.execute_id (model := Call.Control.model services)
      (allowAllocation := false) environment state).trans
      (State.mapHistory_decision _ state
        (fun value : services.HiddenState × History => (value.1, (value.2, ()))))))
    (QuditShift.supported_mapHistory focus 0 state
      (fun value : services.HiddenState × History => (value.1, (value.2, ()))) supported)

private lemma actual_window_reset_range_preserves
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (focus : Fin ctx.systemCount)
    (supported : QuditShift.WireSupported focus 0 state) :
    QuditShift.WireSupported focus 0
      ((Circuit.forRange active fun bit =>
        QuditShift.resetCircuit (ports.wires bit)
          (QubitReadouts.outputAt _ (ports.qubits bit) output)
          (QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
          BitWord.model services false).execute environment Reference state) := by
  induction active generalizing History with
  | zero =>
      exact actual_window_reset_id_supported services environment focus Reference state supported
  | succ active ih =>
      apply actual_window_reset_sequence_supported services environment focus
        (QuditShift.resetCircuit (ports.wires 0)
          (QubitReadouts.outputAt _ (ports.qubits 0) output)
          (QuditShift.qubitRealizations _ _ (ports.qubits 0) .empty) BitWord.model services false)
        (Circuit.forRange active fun bit =>
          QuditShift.resetCircuit (ports.wires bit.succ)
            (QubitReadouts.outputAt _ (ports.qubits bit.succ) output)
            (QuditShift.qubitRealizations _ _ (ports.qubits bit.succ) .empty)
            BitWord.model services false) Reference state
      exact ih ports.tail _ (actual_window_reset_one_preserves ports output 0 services
        environment Reference state focus supported)

private lemma actual_window_reset_range_supported
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (index : Fin active) :
    QuditShift.WireSupported (ports.wires index) 0
      ((Circuit.forRange active fun bit =>
        QuditShift.resetCircuit (ports.wires bit)
          (QubitReadouts.outputAt _ (ports.qubits bit) output)
          (QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
          BitWord.model services false).execute environment Reference state) := by
  induction active generalizing History with
  | zero => exact Fin.elim0 index
  | succ active ih =>
      refine Fin.cases ?_ (fun next => ?_) index
      · apply actual_window_reset_sequence_supported services environment (ports.wires 0)
          (QuditShift.resetCircuit (ports.wires 0)
            (QubitReadouts.outputAt _ (ports.qubits 0) output)
            (QuditShift.qubitRealizations _ _ (ports.qubits 0) .empty)
            BitWord.model services false)
          (Circuit.forRange active fun bit =>
            QuditShift.resetCircuit (ports.wires bit.succ)
              (QubitReadouts.outputAt _ (ports.qubits bit.succ) output)
              (QuditShift.qubitRealizations _ _ (ports.qubits bit.succ) .empty)
              BitWord.model services false) Reference state
        exact actual_window_reset_range_preserves ports.tail output services environment Reference
          _ (ports.wires 0)
          (actual_window_reset_one_zero ports output 0 services environment Reference state)
      · apply actual_window_reset_sequence_supported services environment (ports.wires next.succ)
          (QuditShift.resetCircuit (ports.wires 0)
            (QubitReadouts.outputAt _ (ports.qubits 0) output)
            (QuditShift.qubitRealizations _ _ (ports.qubits 0) .empty)
            BitWord.model services false)
          (Circuit.forRange active fun bit =>
            QuditShift.resetCircuit (ports.wires bit.succ)
              (QubitReadouts.outputAt _ (ports.qubits bit.succ) output)
              (QuditShift.qubitRealizations _ _ (ports.qubits bit.succ) .empty)
              BitWord.model services false) Reference state
        exact ih ports.tail _ next

/-- The actual compiled reset constructor establishes zero on every selected physical wire. -/
private lemma actual_window_reset_supported
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (index : Fin active) :
    QuditShift.WireSupported (ports.wires index) 0
      ((actualWindowResetCode ports output services).execute environment Reference state) := by
  exact Eq.mpr (congrArg (QuditShift.WireSupported (ports.wires index) 0)
    (Circuit.execute_identity_embed (model := Call.Control.model services)
      (allowAllocation := true)
      (Circuit.forRange active fun bit =>
        QuditShift.resetCircuit (ports.wires bit)
          (QubitReadouts.outputAt _ (ports.qubits bit) output)
          (QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
          BitWord.model services false) environment Reference state))
    (actual_window_reset_range_supported ports output services environment Reference state index)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
