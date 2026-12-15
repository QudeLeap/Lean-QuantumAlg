/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Execution
import all QuantumAlg.Core.Execution.Circuit.Associativity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program

/-!
# The actual common multiplication child

The original third query, enable, square, normal test, complete measured
Call and final clear remain actual instructions. Only the native clear's
matrix identity changes execution; the separate associativity certificate
regroups unchanged instructions and retains every independent path.
No ordered-event or resource equality follows from the matrix identity.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData
noncomputable section
open Execution

private def clearSuffixCode {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (initial : Circuit (Call.Control.model services) ctx ctx false)
    (last : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  initial.seq (nativeUnitCode last)

private lemma clear_suffix_matrix {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (initial : Circuit (Call.Control.model services) ctx ctx false)
    (left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (clearSuffixCode initial left).execute environment Reference state =
      (clearSuffixCode initial right).execute environment Reference state := by
  exact native_after_execute_eq_of_matrix initial left right environment same Reference state

private def prefixOneClearCode {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first initial : Circuit (Call.Control.model services) ctx ctx false)
    (last : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  first.seq (clearSuffixCode  initial last)

private lemma prefix_one_clear_matrix {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first initial : Circuit (Call.Control.model services) ctx ctx false)
    (left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (prefixOneClearCode first initial left).execute environment Reference state =
      (prefixOneClearCode first initial right).execute
        environment Reference state := by
  have changed := clear_suffix_matrix  initial left right environment same Reference
    (History := History × first.Path) (first.execute environment Reference state)
  have mapped := sequence_history_congr (ctx := ctx) (services := services)
    (Reference := Reference) (History := History) (First := first.Path)
    (Second := initial.Path × Unit) changed
  have before := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    first (clearSuffixCode  initial left) state
  have after := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    first (clearSuffixCode  initial right) state
  exact before.trans (mapped.trans after.symm)

private def prefixTwoClearCode {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first second initial : Circuit (Call.Control.model services) ctx ctx false)
    (last : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  first.seq (prefixOneClearCode second initial last)

private lemma prefix_two_clear_matrix {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first second initial : Circuit (Call.Control.model services) ctx ctx false)
    (left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (prefixTwoClearCode first second initial left).execute environment Reference state =
      (prefixTwoClearCode first second initial right).execute
        environment Reference state := by
  have changed := prefix_one_clear_matrix second initial left right environment same Reference
    (History := History × first.Path) (first.execute environment Reference state)
  have mapped := sequence_history_congr (ctx := ctx) (services := services)
    (Reference := Reference) (History := History) (First := first.Path)
    (Second := second.Path × (initial.Path × Unit)) changed
  have before := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    first (prefixOneClearCode second initial left) state
  have after := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    first (prefixOneClearCode second initial right) state
  exact before.trans (mapped.trans after.symm)

private def prefixThreeClearCode {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first second third initial : Circuit (Call.Control.model services) ctx ctx false)
    (last : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  first.seq (prefixTwoClearCode second third initial last)

private lemma prefix_three_clear_matrix {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first second third initial : Circuit (Call.Control.model services) ctx ctx false)
    (left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (prefixThreeClearCode first second third initial left).execute environment Reference state =
      (prefixThreeClearCode first second third initial right).execute
        environment Reference state := by
  have changed := prefix_two_clear_matrix second third initial left right environment same Reference
    (History := History × first.Path) (first.execute environment Reference state)
  have mapped := sequence_history_congr (ctx := ctx) (services := services)
    (Reference := Reference) (History := History) (First := first.Path)
    (Second := second.Path × (third.Path × (initial.Path × Unit))) changed
  have before := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    first (prefixTwoClearCode second third initial left) state
  have after := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    first (prefixTwoClearCode second third initial right) state
  exact before.trans (mapped.trans after.symm)

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

private def literalMultiplicationQuery : Circuit (Call.Control.model services) ctx ctx false :=
  (data.source.code params data.physical.within (services := services) 2)

private def literalMultiplicationEnable : Circuit (Call.Control.model services) ctx ctx false :=
  (data.physical.native (services := services)
      (Enable.program capacity data.physical.stream data.physical.width data.physical.widthBound))

private def literalMultiplicationSquare : Circuit (Call.Control.model services) ctx ctx false :=
  (data.physical.native (services := services) (SubtractSquare.program data.physical))

private def literalMultiplicationNormalPair : Circuit (Call.Control.model services) ctx ctx false :=
  (Call.Sparse.Multiplication.normalPairCode (services := services) data.physical)

/-- The original third query and native operands precede the same complete measured Call. -/
def inverseLiteralMultiplicationCode : Circuit (Call.Control.model services) ctx ctx false :=
  prefixThreeClearCode
    (data.literalMultiplicationQuery (services := services))
    (data.literalMultiplicationEnable (services := services))
    (data.literalMultiplicationSquare (services := services))
    (data.literalMultiplicationNormalPair (services := services))
    data.inverseClearNative

/-- The matrix bridge replaces only the last real native clear, on every complete joint state. -/
lemma inverse_literal_multiplication_execute
    (environment : ((Call.Control.model services).Environment))
    (Reference : Register) {History : Type} [Fintype History]
    (state : (State ctx Reference (services.HiddenState × History))) :
    (show State ctx Reference (services.HiddenState × (History ×
        ((data.literalMultiplicationQuery (services := services)).Path ×
          (Unit × (Unit ×
            ((data.literalMultiplicationNormalPair (services := services)).Path × Unit)))))) from
      (data.inverseLiteralMultiplicationCode (services := services)).execute
      environment Reference state) =
    (show State ctx Reference (services.HiddenState × (History ×
        ((data.literalMultiplicationQuery (services := services)).Path ×
          (Unit × (Unit ×
            ((data.literalMultiplicationNormalPair (services := services)).Path × Unit)))))) from
      ((data.literalMultiplicationQuery (services := services)).seq
        (data.multiplicationSuffixCode (services := services))).execute
          environment Reference state) := by
  exact prefix_three_clear_matrix (ctx := ctx) (services := services)
    (data.literalMultiplicationQuery (services := services))
    (data.literalMultiplicationEnable (services := services))
    (data.literalMultiplicationSquare (services := services))
    (data.literalMultiplicationNormalPair (services := services))
    data.inverseClearNative data.forwardClearNative environment
    (data.clearNative_matrix environment.quantum) Reference state

/-- Only parentheses change here: every actual inverse-clear event and native path remains. -/
def commonMultiplicationReassociation :
    Circuit.OperationalEquiv
      (data.inverseLiteralMultiplicationCode (services := services))
      (data.commonChainChildren (services := services)).multiply := by
  let core := Circuit.seqAssocOperationalEquiv
    (data.physical.native (services := services) (Chain.Normal.program capacity))
    (data.physical.code (services := services) .multiplication)
    (data.physical.native (services := services)
      (Enable.inverseProgram capacity data.physical.stream data.physical.width
        data.physical.widthBound))
  let squared := Circuit.OperationalEquiv.prepend
    (data.literalMultiplicationSquare (services := services)) core
  let enabled := Circuit.OperationalEquiv.prepend
    (data.literalMultiplicationEnable (services := services))
    squared
  exact Circuit.OperationalEquiv.prepend
    (data.literalMultiplicationQuery (services := services)) enabled

/-- The actual shared multiplication child has the original complete execution on its true paths. -/
lemma common_multiplication_execute
    (environment : ((Call.Control.model services).Environment))
    (Reference : Register) {History : Type} [Fintype History]
    (state : (State ctx Reference (services.HiddenState × History))) :
    (show State ctx Reference (services.HiddenState × (History ×
        ((data.literalMultiplicationQuery (services := services)).Path ×
          (Unit × (Unit ×
            ((data.literalMultiplicationNormalPair (services := services)).Path × Unit)))))) from
      (((data.commonChainChildren (services := services)).multiply.execute
      environment Reference state).mapHistory
        (fun history => (history.1, (history.2.1,
          (data.commonMultiplicationReassociation (services := services)).path.symm
            history.2.2))))) =
    (show State ctx Reference (services.HiddenState × (History ×
        ((data.literalMultiplicationQuery (services := services)).Path ×
          (Unit × (Unit ×
            ((data.literalMultiplicationNormalPair (services := services)).Path × Unit)))))) from
      ((data.literalMultiplicationQuery (services := services)).seq
        (data.multiplicationSuffixCode (services := services))).execute
          environment Reference state) := by
  have grouped := (data.commonMultiplicationReassociation (services := services)).execute
    environment Reference state
  exact grouped.symm.trans (data.inverse_literal_multiplication_execute
    environment Reference state)

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
