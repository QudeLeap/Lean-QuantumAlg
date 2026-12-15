/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Placement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query.Record
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Store

/-!
# The physical Shor query on the original modulus-indexed bank

At the original modulus width, the fixed physical sequence reads the
original selected base and applies the original complete bank operator.
The Store and the arbitrary external Reference retain their joint matrix.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {N : Nat} {ctx : RuntimeCtx .quantum}

/-- The original bank supplies exactly the ordered wires of the capacity query at this width. -/
lemma originalBankWires (same : ctx.quantumWires = (Runtime.layout N).wires) :
    (layout (modulusBits N)).wires = ctx.quantumLayout.wires :=
  (ctx.quantumLayout_wires.trans same).symm

/-- The actual query token equals the old stored-base projection for every Store. -/
lemma original_parameter_word (same : ctx.quantumWires = (Runtime.layout N).wires)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N))) (store : Store ctx) :
    (descriptor (originalBankWires same) (.first parameter)).readWord store =
      Runtime.selectedBase (N := N) (store.read parameter) := by
  have read := congrArg (fun value : (CShape.unsignedWord (modulusBits N)).Value => value.toNat)
    (invoke_read_base (originalBankWires same) (.first parameter) store)
  apply Fin.ext
  change ((descriptor (originalBankWires same) (.first parameter)).readWord store).val =
    (store.read parameter).first.toNat
  exact read

/-- The executed physical word has the original operator on all bank coordinates. -/
lemma original_parameter_operator (same : ctx.quantumWires = (Runtime.layout N).wires)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (environment : (Runtime.executionModel N).Environment) (store : Store ctx) :
    operator (originalBankWires same) (.first parameter) environment store =
      (Runtime.member N same (store.read parameter)).matrix environment.quantum := by
  let placed := fun word : Fin (2 ^ modulusBits N) =>
    (unitaryOfEqualWires (layout (modulusBits N)) ctx.quantumLayout (originalBankWires same)
      (DeclaredSource.circuit (modulusBits N) (2 * modulusBits N) word)).matrix environment.quantum
  exact congrArg placed (original_parameter_word same parameter store)

/-- The actual physical sequence acts on each entire original Store and Reference block. -/
lemma original_parameter_store_matrix (same : ctx.quantumWires = (Runtime.layout N).wires)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (environment : (Runtime.executionModel N).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((Runtime.executionModel N).HiddenState × History))
    (original : Store ctx) :
    (((code (originalBankWires same) (.first parameter)).execute
        environment Reference state).filterClassical
        (fun entry => entry.1 = original)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary (UnitaryOperator.prodTensor
        ((Runtime.member N same (original.read parameter)).matrix environment.quantum)
        (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix := by
  let wires := originalBankWires same
  let input := CInputRef.first parameter
  have actual := Circuit.unitaryRecord_store_matrix (code wires input)
    (operator wires input environment) (path wires input) environment state
    (code_record wires input environment Reference state (fun _ _ => trivial)) original
  exact actual.trans (congrArg (fun op : UnitaryOperator ctx.register =>
    (DensityOperator.applyUnitary (UnitaryOperator.prodTensor op (1 : UnitaryOperator Reference))
      (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix)
      (original_parameter_operator same parameter environment original))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
