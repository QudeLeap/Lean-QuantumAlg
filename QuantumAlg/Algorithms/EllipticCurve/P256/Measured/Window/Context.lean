/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context
public import QuantumAlg.Core.Base.Accounting.Shape
public import QuantumAlg.Algorithms.EllipticCurve.P256.DomainParameters
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit

/-! # Public contexts of the common P-256 execution -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

noncomputable section

/-- The six borrowed fields of the 2,052-bit caller record, before workspace allocation. -/
public def Pre : RuntimeCtx .quantum := endpointPre

/-- The actual retained bank, classical cells and paid optional-result destination. -/
public def Post : RuntimeCtx .quantum := endpointPost

/-- The literal optional 260-bit scalar returned by the final native pack. -/
public def OutputShape : CShape := .option (.unsignedWord 260)

/-- The common borrowed input record has no caller quantum bank. -/
lemma pre_noQuantum : Pre.quantumWires = [] := endpointEmpty

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
