/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Cast

/-! # The actual path equality preserves the bank's operator and the full returned Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.Modular Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma retype_path_kernel_store {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [Fintype History] [Fintype Outcome]
    {state : State ctx Reference (model.HiddenState × History)}
    {first last : Circuit model ctx ctx true} (same : first = last)
    (before : PathKernel state first Outcome)
    (entry : Store ctx × (model.HiddenState × History)) (outcome : Outcome) :
    ((PathKernel.retype same before).measure.kernel.record entry outcome).1 =
      (before.measure.kernel.record entry outcome).1 := by
  subst last
  rfl

private lemma retype_path_kernel_column {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [Fintype History] [Fintype Outcome]
    {state : State ctx Reference (model.HiddenState × History)}
    {first last : Circuit model ctx ctx true} (same : first = last)
    (before : PathKernel state first Outcome)
    (entry : Store ctx × (model.HiddenState × History)) (outcome : Outcome) :
    (PathKernel.retype same before).measure.kernel.operator entry outcome =
      before.measure.kernel.operator entry outcome := by
  subst last
  rfl

private def exact_raw_fed_retyped_output {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : (rawFedSourceHead bank ports scratch coordinates services environment Reference).code =
      last) :=
  let raw := raw_fed_source_path_kernel bank ports scratch coordinates services environment spec
    Reference state clear
  PLift.up (retype_path_kernel_after same raw)

private def aligned_replace_finish {C D Outcome : Type}
    [Fintype C] [Fintype D] [Fintype Outcome] {R : Register}
    {input : ExecutionState C R} {first last : ExecutionState D R}
    (actual : AlignedMeasuredColumn (Outcome := Outcome) input first) (same : first = last) :
    AlignedMeasuredColumn (Outcome := Outcome) input last :=
  certify_kernel_output actual.kernel (actual.exactOutput.trans same)

private def retype_raw_fed_aligned_kernel {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : (rawFedSourceHead bank ports scratch coordinates services environment Reference).code =
      last) :=
  let raw := raw_fed_source_path_kernel bank ports scratch coordinates services environment spec
    Reference state clear
  let shifted := retype_raw_fed_path_kernel bank ports scratch coordinates services
    environment spec Reference state clear (last := last) same
  aligned_replace_finish shifted.measure (retype_path_kernel_after same raw)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
