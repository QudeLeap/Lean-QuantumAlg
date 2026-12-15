/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Preparation
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Adder
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Program

/-!
# Runtime modular row with two actual measured additions

The first paid comparison writes the negative of the actual prepared threshold.
The second adder reads that same returned scratch cell. Both measured additions
reuse the caller's record bank and retain their distinct chronological paths.
This is the internal width-at-least-two row, not a public-domain restriction.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- The actual five stages read their operands from the chronological runtime Store. -/
def body (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (Comparison.complete layout wide physical sameWires scratch.thresholdRead
    scratch.negative scratch.isZero).seq
      ((Adder.wideCode layout.adderLayout wide physical sameWires offset output).seq
        ((Circuit.unitary (native physical sameWires layout.toggleFlagGates)).seq
          ((Adder.wideCode layout.adderLayout wide physical sameWires
            scratch.negativeRead output).seq
              (Comparison.complete layout wide physical sameWires offset
                scratch.negative scratch.isZero))))

/-- The nonzero arm first pays for the actual modulus-minus-offset subtraction. -/
def active (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (Native.leaf (differenceOp modulus offset scratch)).seq
    (body layout wide physical sameWires offset scratch output)

/-- The original zero-offset quantum identity is selected by the actual paid zero test. -/
def code (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (test modulus offset scratch).seq
    (.ifBit scratch.zeroRead
      (Circuit.id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx)
      (active layout wide physical sameWires modulus offset scratch output))

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
