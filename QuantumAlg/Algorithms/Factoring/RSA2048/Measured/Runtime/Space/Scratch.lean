/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Recovery
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Round

/-! # Dominant classical scratch of the complete fixed RSA-2048 procedure -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

attribute [local irreducible] Member.Trial.roundScratch

private lemma roundScratch_model_bits {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.RoundScratch N .classicalBits ≤ 75_614_273 := by
  let bits := fun width => Member.Trial.roundScratch width .classicalBits
  have same : bits (arithmeticBits N) = bits 2_048 :=
    congrArg bits (NativeRSA2048.model_arithmeticBits_eq model)
  exact same.trans_le roundScratch_classicalBits_le

private lemma recovery_maximum (source setup round recovery select limit : Nat)
    (sourceBound : source ≤ limit) (setupBound : setup ≤ limit) (roundBound : round ≤ limit)
    (recoveryExact : recovery = limit) (selectBound : select ≤ limit) :
    max source (max setup (max round (max recovery select))) = limit := by
  subst recovery
  rw [max_eq_left selectBound, max_eq_right roundBound, max_eq_right setupBound,
    max_eq_right sourceBound]

private def scalarScratch (modulusWidth arithmeticWidth round recovery : Nat) : Nat :=
  max (9 * modulusWidth + 14) (max (8 * arithmeticWidth + 2)
    (max round (max recovery (2 * modulusWidth + 2))))

private lemma scalarScratch_fixed (modulusWidth arithmeticWidth round recovery : Nat)
    (modulusFixed : modulusWidth = 2_048) (arithmeticFixed : arithmeticWidth = 2_048)
    (roundBound : round ≤ 75_614_273) (recoveryFixed : recovery = 1_053_147_832_711) :
    scalarScratch modulusWidth arithmeticWidth round recovery = 1_053_147_832_711 := by
  subst modulusWidth
  subst arithmeticWidth
  have sourceBound : 9 * 2_048 + 14 ≤ 1_053_147_832_711 := by norm_num
  have setupBound : 8 * 2_048 + 2 ≤ 1_053_147_832_711 := by norm_num
  have selectBound : 2 * 2_048 + 2 ≤ 1_053_147_832_711 := by norm_num
  have fitsRound : round ≤ 1_053_147_832_711 :=
    roundBound.trans (by norm_num : 75_614_273 ≤ 1_053_147_832_711)
  exact recovery_maximum (9 * 2_048 + 14) (8 * 2_048 + 2) round recovery
    (2 * 2_048 + 2) 1_053_147_832_711 sourceBound setupBound fitsRound recoveryFixed selectBound

private lemma fixedWidth : NativeRSA2048.modulusBits = 2_048 := by
  norm_num [NativeRSA2048.modulusBits, NativeRSA2048.primeBits]

private lemma sourceScratchBits (N : Nat) :
    RSA.Measured.Runtime.SourceScratch N .classicalBits =
      9 * ShorStyle.Canonical.modulusBits N + 14 := rfl

private lemma setupScratchBits (N : Nat) :
    RSA.Measured.Runtime.SetupScratch N .classicalBits = 8 * arithmeticBits N + 2 := rfl

private lemma selectScratchBits (N : Nat) :
    RSA.Measured.Runtime.SelectScratch N .classicalBits = 2 * modulusBits N + 2 := rfl

private lemma maxScratch_projection (source setup round recovery choose : SpacePool .quantum) :
    (SpacePool.max source (SpacePool.max setup (SpacePool.max round
      (SpacePool.max recovery choose)))) .classicalBits =
      max (source .classicalBits) (max (setup .classicalBits) (max (round .classicalBits)
        (max (recovery .classicalBits) (choose .classicalBits)))) := rfl

private lemma scratchScalars (source setup round recovery choose width native : Nat)
    (first : source = 9 * width + 14) (second : setup = 8 * native + 2)
    (last : choose = 2 * width + 2) :
    max source (max setup (max round (max recovery choose))) =
      scalarScratch width native round recovery := by
  simp only [first, second, last, scalarScratch]

private lemma sourceWidth_eq (N : Nat) :
    ShorStyle.Canonical.modulusBits N = EkeraHastadStyle.Canonical.modulusBits N := rfl

private lemma scalarScratch_projection (N : Nat) :
    RSA.Measured.Runtime.runtimeScratchSpace N .classicalBits =
      scalarScratch (EkeraHastadStyle.Canonical.modulusBits N) (arithmeticBits N)
        (RSA.Measured.Runtime.RoundScratch N .classicalBits)
        (RSA.Measured.Runtime.RecoveryScratch N .classicalBits) := by
  let source := RSA.Measured.Runtime.SourceScratch N
  let setup := RSA.Measured.Runtime.SetupScratch N
  let round := RSA.Measured.Runtime.RoundScratch N
  let recovery := RSA.Measured.Runtime.RecoveryScratch N
  let choose := RSA.Measured.Runtime.SelectScratch N
  let width := EkeraHastadStyle.Canonical.modulusBits N
  let native := arithmeticBits N
  have first : source .classicalBits = 9 * width + 14 :=
    (sourceScratchBits N).trans (congrArg (fun bits => 9 * bits + 14) (sourceWidth_eq N))
  have next : setup .classicalBits = 8 * native + 2 := setupScratchBits N
  have last : choose .classicalBits = 2 * width + 2 := selectScratchBits N
  have scalar := scratchScalars (source .classicalBits) (setup .classicalBits)
    (round .classicalBits) (recovery .classicalBits) (choose .classicalBits)
    width native first next last
  change (SpacePool.max source (SpacePool.max setup (SpacePool.max round
    (SpacePool.max recovery choose)))) .classicalBits = _
  exact (maxScratch_projection source setup round recovery choose).trans scalar

lemma runtimeScratch_classicalBits {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.runtimeScratchSpace N .classicalBits = 1_053_147_832_711 := by
  have modulus : EkeraHastadStyle.Canonical.modulusBits N = NativeRSA2048.modulusBits :=
    NativeRSA2048.model_modulusBits_eq (N := N) model
  have width : arithmeticBits N = NativeRSA2048.modulusBits :=
    NativeRSA2048.model_arithmeticBits_eq (N := N) model
  have bounded := scalarScratch_fixed
    (EkeraHastadStyle.Canonical.modulusBits N) (arithmeticBits N)
    (RSA.Measured.Runtime.RoundScratch N .classicalBits)
    (RSA.Measured.Runtime.RecoveryScratch N .classicalBits)
    (modulus.trans fixedWidth) (width.trans fixedWidth)
    (roundScratch_model_bits model) (recoveryScratch_classicalBits model)
  exact (scalarScratch_projection N).trans bounded

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
