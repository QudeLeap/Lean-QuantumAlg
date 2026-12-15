/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Resources

/-! # Exact same-path accounting for the native trial and its complete restart -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

noncomputable section

open Execution
open ShortDLP.CompiledMAU.Recycling.Measured

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

/-- One original width-indexed native packing event is charged to every terminal. -/
def packingEvent (m ell : Nat) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.packFiniteBits (resultBits m ell))))

/-- A prepared bank's actual member path is followed by the one paid packing event. -/
lemma sampled_trace
    (path : (sampled caller noQuantum m ell width generator target modulus result).Path) :
    (sampled caller noQuantum m ell width generator target modulus result).eventTrace path =
      (Member.program caller noQuantum m ell width generator target modulus).eventTrace path.1 ++
        [packingEvent m ell] := by
  change _ ++ (pack caller noQuantum m ell width result).eventTrace path.2 = _
  simp only [pack, Packing.measuredPacking_eventTrace, packingEvent]

/-- Standalone trial accounting retains preparation, the same member path and native packing. -/
lemma program_trace
    (path : (program caller noQuantum m ell width generator target modulus result).Path) :
    (program caller noQuantum m ell width generator target modulus result).eventTrace path =
      ((Preparation.runtimePrepare caller noQuantum m ell width modulus).eventTrace path.1.1 ++
        (Member.program caller noQuantum m ell width generator target modulus).eventTrace
          path.1.2) ++ [packingEvent m ell] := by
  change (_ ++ _) ++ (pack caller noQuantum m ell width result).eventTrace path.2 = _
  simp only [pack, Packing.measuredPacking_eventTrace, packingEvent]

/-- Complete retry accounting retains the bank reset and the actual modulus-dependent reload. -/
lemma round_trace
    (path : (round caller noQuantum m ell width generator target modulus result).Path) :
    (round caller noQuantum m ell width generator target modulus result).eventTrace path =
      ((Member.program caller noQuantum m ell width generator target modulus).eventTrace
        path.1.1 ++ [packingEvent m ell]) ++
          ((BankReset.code caller noQuantum m ell width).eventTrace path.2.1 ++
            (Preparation.seedProgram width (context_wires caller noQuantum m ell width)
              (Stream.input caller noQuantum m ell width modulus)).eventTrace path.2.2) := by
  change (sampled caller noQuantum m ell width generator target modulus result).eventTrace
    path.1 ++ (_ ++ _) = _
  rw [sampled_trace]

/-- The actual paid adapter adds zero quantum time. -/
lemma sampled_time
    (path : (sampled caller noQuantum m ell width generator target modulus result).Path) :
    (sampled caller noQuantum m ell width generator target modulus result).quantumTime path =
      (Member.program caller noQuantum m ell width generator target modulus).quantumTime
        path.1 := by
  change (Member.program caller noQuantum m ell width generator target modulus).quantumTime
    path.1 + (pack caller noQuantum m ell width result).quantumTime path.2 = _
  have packed : (pack caller noQuantum m ell width result).quantumTime path.2 = 0 :=
    Packing.measuredPacking_quantumTime caller noQuantum m ell width
      (destination caller noQuantum m ell width result) path.2
  rw [packed, Nat.add_zero]

/-- The allocated trial adds at most one quantum layer before its actual member. -/
lemma program_time
    (path : (program caller noQuantum m ell width generator target modulus result).Path) :
    (program caller noQuantum m ell width generator target modulus result).quantumTime path ≤
      1 + (Member.program caller noQuantum m ell width generator target modulus).quantumTime
        path.1.2 := by
  change ((Preparation.runtimePrepare caller noQuantum m ell width modulus).quantumTime
      path.1.1 + (Member.program caller noQuantum m ell width generator target modulus).quantumTime
      path.1.2) + (pack caller noQuantum m ell width result).quantumTime path.2 ≤ _
  have packed : (pack caller noQuantum m ell width result).quantumTime path.2 = 0 :=
    Packing.measuredPacking_quantumTime caller noQuantum m ell width
      (destination caller noQuantum m ell width result) path.2
  rw [packed, Nat.add_zero]
  exact Nat.add_le_add_right
    (Preparation.runtimePrepare_time caller noQuantum m ell width modulus path.1.1) _

/-- The original parallel reset and paid runtime reload add at most two quantum layers. -/
lemma restart_time (path : (restart caller noQuantum m ell width modulus).Path) :
    (restart caller noQuantum m ell width modulus).quantumTime path ≤ 2 := by
  change (BankReset.code caller noQuantum m ell width).quantumTime path.1 +
    (Preparation.seedProgram width (context_wires caller noQuantum m ell width)
      (Stream.input caller noQuantum m ell width modulus)).quantumTime path.2 ≤ _
  exact Nat.add_le_add
    (BankReset.measuredBankReset_quantumTime caller noQuantum m ell width path.1)
    (Preparation.seedProgram_time width (context_wires caller noQuantum m ell width)
      (Stream.input caller noQuantum m ell width modulus) path.2)

/-- A complete retry charges the actual member time and the same-bank restart. -/
lemma round_time
    (path : (round caller noQuantum m ell width generator target modulus result).Path) :
    (round caller noQuantum m ell width generator target modulus result).quantumTime path ≤
      (Member.program caller noQuantum m ell width generator target modulus).quantumTime
        path.1.1 + 2 := by
  change (sampled caller noQuantum m ell width generator target modulus result).quantumTime
    path.1 + (restart caller noQuantum m ell width modulus).quantumTime path.2 ≤ _
  rw [sampled_time]
  exact Nat.add_le_add_left (restart_time caller noQuantum m ell width modulus path.2) _

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
