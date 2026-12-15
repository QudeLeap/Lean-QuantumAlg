/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Construction

/-!
# Modular power with a stored modulus

Only public word widths determine this program. The caller supplies actual
base, exponent and extended modulus references; a paid copy captures the
modulus before the reused fixed-bit exponent loop. The three lexical cells
and the final result copy are the same real allocation and release path as
in the original native implementation. No modulus specification selects code.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width exponentWidth : Nat}

/-- Copy the caller's complete modulus, including the boundary bit, into the real scratch cell. -/
def copyModulusOp (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1))
      (powerCtx ctx width) (powerCtx ctx width) :=
  .wordUnary .copy (width + 1) (powerCtx ctx width)
    (underPower modulus width) (modulusCell ctx width)

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Every setup operation and exponent bit acts on the actual stored runtime inputs. -/
def powerBody (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :
    Circuit model (powerCtx ctx width) (powerCtx ctx width) :=
  .seq (BitWord.instruction (execution := model) (unpackBaseOp base))
    (.seq (BitWord.instruction (execution := model) (copyModulusOp modulus))
      (.seq (BitWord.instruction (execution := model) (initializeOp ctx width))
        (.seq (exponentCircuit (model := model)
          (wordRead (baseCell ctx width)) (underPower exponent width)
          (wordRead (modulusCell ctx width)) (accumulatorCell ctx width))
          (BitWord.instruction (execution := model) (copyResultOp output)))))

/-- A width-only native program reads the modulus and releases exactly its three scratch cells. -/
def into (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  .workspace ctx ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (.workspace (modulusCtx ctx width) (modulusCtx ctx width).canonicalFreshKey
      (.unsignedWord width) (modulusCtx ctx width).canonicalFreshKey_fresh
      (.workspace (baseCtx ctx width) (baseCtx ctx width).canonicalFreshKey
        (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh
        (powerBody (model := model) modulus base exponent output)))

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime
