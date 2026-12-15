/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned

/-! # Transport the original finite outcome kernel along equality of the actual code -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.Modular Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private structure KernelWithResult {C D Outcome : Type}
    [Fintype C] [Fintype D] [Fintype Outcome] {R : Register}
    (state : ExecutionState C R) where
  after : ExecutionState D R
  measure : AlignedMeasuredColumn (Outcome := Outcome) state after

private abbrev PathKernel {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (code : Circuit model ctx ctx true) (Outcome : Type) [Fintype Outcome] :=
  KernelWithResult (D := Store ctx × (model.HiddenState × (History × code.Path)))
    (Outcome := Outcome) state

private def PathKernel.retype {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [Fintype History] [Fintype Outcome]
    {state : State ctx Reference (model.HiddenState × History)}
    {first last : Circuit model ctx ctx true} (same : first = last)
    (before : PathKernel state first Outcome) : PathKernel state last Outcome := by
  subst last
  exact before

private def pack_path_kernel {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [Fintype History] [Fintype Outcome]
    {code : Circuit model ctx ctx true} {state : State ctx Reference (model.HiddenState × History)}
    {after : State ctx Reference (model.HiddenState × (History × code.Path))}
    (measured : AlignedMeasuredColumn (Outcome := Outcome) state after) :
    PathKernel state code Outcome :=
  KernelWithResult.mk after measured

private lemma retype_path_kernel_after {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [Fintype History] [Fintype Outcome]
    {state : State ctx Reference (model.HiddenState × History)}
    {first last : Circuit model ctx ctx true} (same : first = last)
    (before : PathKernel state first Outcome) :
    (PathKernel.retype same before).after =
      cast (congrArg (fun code => State ctx Reference (model.HiddenState ×
        (History × code.Path))) same) before.after := by
  subst last
  rfl

private def raw_fed_source_path_kernel {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let head := rawFedSourceHead bank ports scratch coordinates services environment Reference
  let actual := certified_raw_fed_source_window bank ports scratch coordinates services
    environment spec Reference state clear
  pack_path_kernel (model := Call.Control.model services) (code := head.code)
    (state := state) (after := head.fed History state) actual

private def retype_raw_fed_path_kernel {params : Arithmetic.Sparse.Parameters}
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
  PathKernel.retype (model := Call.Control.model services) same raw

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
