/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Endpoint
public import QuantumAlg.Components.Classical.Model.BitWord.Execution
public import QuantumAlg.Util.Classical.TerminalDecode
import all QuantumAlg.Algorithms.Classical.Endpoint
import all QuantumAlg.Components.Classical.TerminalDecode.Retained

/-! # One fixed decoder for both stored source bit orders -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode

open ClassicalAlgorithms.TerminalDecode
open ClassicalRoutines.TerminalDecode

noncomputable section

/-- The caller's bit string and its actual order flag (`true` for big endian). -/
public abbrev RuntimeInput (width : Nat) : CShape := .product (.bits width) .bit

/-- The complete context consists of the paired borrowed input and the retained result. -/
public abbrev RuntimePost (width : Nat) : RuntimeCtx .classical :=
  (Standard.pre (RuntimeInput width)).addRetained Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width))

/-- The original source bit order associated with an intrinsic stored flag. -/
public def storedOrder (bigEndian : Bool) : BitOrder :=
  if bigEndian then .bigEndian else .littleEndian

namespace Runtime

/-- The decoder only executes native classical bit and word operations. -/
public abbrev model := ExecutionModel.classical BitWord.model .empty

/-- The incoming store supplies both the source bits and their order flag. -/
public abbrev Pre (width : Nat) := Standard.pre (RuntimeInput width)

/-- The returned store retains the input alongside one decoded word. -/
public abbrev Post (width : Nat) := RuntimePost width

def input (width : Nat) : CInputRef (Pre width) (RuntimeInput width) :=
  Standard.inputRef (RuntimeInput width)

def source (width : Nat) : CInputRef (Pre width) (.bits width) := .first (input width)

def flag (width : Nat) : CInputRef (Pre width) .bit := .second (input width)

def retainedSource (width : Nat) : CInputRef (Post width) (.bits width) :=
  (source width).underRetained Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width))

def retainedFlag (width : Nat) : CInputRef (Post width) .bit :=
  (flag width).underRetained Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width))

def output (width : Nat) : CWriteRef (Post width) (.unsignedWord width) :=
  CWriteRef.retainedHead (Pre width) Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width))

def readOutput (width : Nat) : CInputRef (Post width) (.unsignedWord width) :=
  ClassicalRoutines.TerminalDecode.resultRef (Pre width) width Standard.resultKey
    (Standard.resultFresh (RuntimeInput width))

abbrev retain (width : Nat) : Circuit model (Pre width) (Post width) :=
  .retain (model := model) (Pre width) Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width))

def arm (width : Nat) (order : BitOrder) : Circuit model (Post width) (Post width) :=
  into (model := model) order (retainedSource width) (output width)

abbrev route (width : Nat) : Circuit model (Post width) (Post width) :=
  .ifBit (retainedFlag width) (arm width .bigEndian) (arm width .littleEndian)

abbrev code (width : Nat) : Circuit model (Pre width) (Post width) :=
  .seq (retain width) (route width)

end Runtime

/-- The decoder reads its source order from the same stored input it decodes. -/
public def uniformAlgorithm (width : Nat) :
    Algorithm (.classical BitWord.model .empty) (Standard.pre (RuntimeInput width))
      (RuntimePost width) (.unsignedWord width) where
  run := Standard.run (Runtime.code width)

end

end QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode
