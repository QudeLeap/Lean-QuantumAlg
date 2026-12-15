/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.StageResources

/-! # Simultaneous lexical space of the actual stored-input measured round -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

open Execution ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

/-- The stored seed reuses the bank and adds one temporary word and one control cell. -/
def reloadScratch (width : Nat) : SpacePool .quantum :=
  SpacePool.ofShape .bit + SpacePool.ofShape (.unsignedWord (width + 1))

/-- Actual native arithmetic, parallel reset and seed loading occur in disjoint scopes. -/
def roundScratch (width : Nat) : SpacePool .quantum :=
  SpacePool.max (Member.memberScratchSpace width)
    (SpacePool.max ((2 * width + 4) • SpacePool.ofShape (.finite 2))
      (reloadScratch width))

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

private abbrev resident := (Bank caller noQuantum m ell width).residentSpace
private abbrev auxiliary := (Bank caller noQuantum m ell width).auxiliarySpace

omit generator target result in
lemma restart_resident_le (path : (restart caller noQuantum m ell width modulus).Path) :
    (restart caller noQuantum m ell width modulus).peakResidentSpace path ≤
      SpacePool.max ((2 * width + 4) • SpacePool.ofShape (.finite 2))
          (reloadScratch width) + resident caller noQuantum m ell width := by
  let reset := BankReset.code caller noQuantum m ell width
  let wires := context_wires caller noQuantum m ell width
  let input := Stream.input caller noQuantum m ell width modulus
  let reload := Preparation.seedProgram width wires input
  let selected : (reset.seq reload).Path := path
  refine (Circuit.peakResidentSpace_seq reset reload selected).le.trans ?_
  apply SpacePool.max_le
  · exact (BankReset.measuredBankReset_resident caller noQuantum m ell width path.1).trans_le
      (fun axis => Nat.add_le_add_right (Nat.le_max_left _ _) _)
  · refine (Preparation.seedProgram_resident width wires input path.2).trans_le ?_
    split
    · exact le_add_of_nonneg_left zero_le
    · rw [← add_assoc]
      exact fun axis => Nat.add_le_add_right (Nat.le_max_right _ _) _

omit generator target result in
lemma restart_auxiliary_le (path : (restart caller noQuantum m ell width modulus).Path) :
    (restart caller noQuantum m ell width modulus).peakAuxiliarySpace path ≤
      SpacePool.max ((2 * width + 4) • SpacePool.ofShape (.finite 2))
          (reloadScratch width) + auxiliary caller noQuantum m ell width := by
  let reset := BankReset.code caller noQuantum m ell width
  let wires := context_wires caller noQuantum m ell width
  let input := Stream.input caller noQuantum m ell width modulus
  let reload := Preparation.seedProgram width wires input
  let selected : (reset.seq reload).Path := path
  refine (Circuit.peakAuxiliarySpace_seq reset reload selected).le.trans ?_
  apply SpacePool.max_le
  · exact (BankReset.measuredBankReset_auxiliary caller noQuantum m ell width path.1).trans_le
      (fun axis => Nat.add_le_add_right (Nat.le_max_left _ _) _)
  · refine (Preparation.seedProgram_auxiliary width wires input path.2).trans_le ?_
    split
    · exact le_add_of_nonneg_left zero_le
    · rw [← add_assoc]
      exact fun axis => Nat.add_le_add_right (Nat.le_max_right _ _) _

/-- The real member, paid pack and restart stay within the actual independent space cap. -/
lemma round_resident_le
    (path : (round caller noQuantum m ell width generator target modulus result).Path) :
    (round caller noQuantum m ell width generator target modulus result).peakResidentSpace path ≤
      roundScratch width + resident caller noQuantum m ell width := by
  let member := Member.program caller noQuantum m ell width generator target modulus
  let packed := pack caller noQuantum m ell width result
  let next := restart caller noQuantum m ell width modulus
  let selected : ((member.seq packed).seq next).Path := path
  refine (Circuit.peakResidentSpace_seq (member.seq packed) next selected).le.trans ?_
  refine SpacePool.max_le ((Circuit.peakResidentSpace_seq member packed selected.1).le.trans ?_) ?_
  · apply SpacePool.max_le
    · exact (Member.member_resident caller noQuantum m ell width generator target modulus
        path.1.1).trans (fun axis => Nat.add_le_add_right (Nat.le_max_left _ _) _)
    · have packPeak : packed.peakResidentSpace path.1.2 =
          resident caller noQuantum m ell width :=
        Circuit.peakResidentSpace_classical _ path.1.2
      exact packPeak.trans_le (le_add_of_nonneg_left zero_le)
  · exact (restart_resident_le caller noQuantum m ell width modulus path.2).trans
      (fun axis => Nat.add_le_add_right (Nat.le_max_right _ _) _)

/-- Auxiliary roles follow the same actual chronological separation of lexical scopes. -/
lemma round_auxiliary_le
    (path : (round caller noQuantum m ell width generator target modulus result).Path) :
    (round caller noQuantum m ell width generator target modulus result).peakAuxiliarySpace path ≤
      roundScratch width + auxiliary caller noQuantum m ell width := by
  let member := Member.program caller noQuantum m ell width generator target modulus
  let packed := pack caller noQuantum m ell width result
  let next := restart caller noQuantum m ell width modulus
  let selected : ((member.seq packed).seq next).Path := path
  refine (Circuit.peakAuxiliarySpace_seq (member.seq packed) next selected).le.trans ?_
  refine SpacePool.max_le ((Circuit.peakAuxiliarySpace_seq member packed selected.1).le.trans ?_) ?_
  · apply SpacePool.max_le
    · exact (Member.member_auxiliary caller noQuantum m ell width generator target modulus
        path.1.1).trans (fun axis => Nat.add_le_add_right (Nat.le_max_left _ _) _)
    · have packPeak : packed.peakAuxiliarySpace path.1.2 =
          auxiliary caller noQuantum m ell width :=
        Circuit.peakAuxiliarySpace_classical _ path.1.2
      exact packPeak.trans_le (le_add_of_nonneg_left zero_le)
  · exact (restart_auxiliary_le caller noQuantum m ell width modulus path.2).trans
      (fun axis => Nat.add_le_add_right (Nat.le_max_right _ _) _)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
