module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20837.Betweenness
public import Papers.arxiv_2410_20837.HybridSyntax
public import Papers.arxiv_2410_20837.BhCalculus

import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Completeness of the Hybrid Logic of Strict Betweenness (`Bh`)

This module formalizes Section 7.2 of Gruszczyński--Zhao (`arXiv:2410.20837v1`), proving soundness
and strong/weak completeness of the hybrid betweenness logic `Bh` with respect to dense linear
betweenness frames without endpoints (`DLBWE`) and the rational frame `(ℚ, betweenOfLt)`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All general canonical-model and Extended Lindenbaum constructions are parameterized over an
arbitrary nominal-free extra axiom set `Ax : Set (BhFormula P Ω)` so they apply directly both to
`Bh` (`BhAx`) and to its Dedekind-complete extension `Bh+` (`BhpAx p₀ q₀`).
-/

public section

namespace Papers.arxiv_2410_20837

universe u v v' w w₁ w₂

/-! ### Syntax and semantics bridge (`BhFormula` ↔ `PolyFormula betaType`) -/

section PolyBridge

variable {P : Type u} {Ω : Type v} {W : Type w}

/-- Embed a `BhFormula P Ω` into the polyadic hybrid language `PolyFormula betaType P Ω`. -/
def BhFormula.toPoly : BhFormula P Ω → PolyFormula betaType P Ω
  | .top => .top
  | .var p => .var p
  | .nom i => .nom i
  | .neg φ => .neg φ.toPoly
  | .and φ ψ => .and φ.toPoly ψ.toPoly
  | .bmod φ ψ => PolyFormula.bmod φ.toPoly ψ.toPoly
  | .at i φ => .at i φ.toPoly

theorem BhFormula.toPoly_def (φ : BhFormula P Ω) :
    φ.toPoly = match φ with
      | .top => .top | .var p => .var p | .nom i => .nom i | .neg ψ => .neg ψ.toPoly
      | .and ψ₁ ψ₂ => .and ψ₁.toPoly ψ₂.toPoly
      | .bmod ψ₁ ψ₂ => PolyFormula.bmod ψ₁.toPoly ψ₂.toPoly
      | .at i ψ => .at i ψ.toPoly := by
  cases φ <;> rfl

@[simp] theorem BhFormula.toPoly_top : (.top : BhFormula P Ω).toPoly = .top := by rfl
@[simp] theorem BhFormula.toPoly_var (p : P) : (.var p : BhFormula P Ω).toPoly = .var p := by rfl
@[simp] theorem BhFormula.toPoly_nom (i : Ω) : (.nom i : BhFormula P Ω).toPoly = .nom i := by rfl
@[simp] theorem BhFormula.toPoly_neg (φ : BhFormula P Ω) : φ.neg.toPoly = φ.toPoly.neg := by rfl
@[simp] theorem BhFormula.toPoly_and (φ ψ : BhFormula P Ω) :
    (φ.and ψ).toPoly = φ.toPoly.and ψ.toPoly := by rfl
@[simp] theorem BhFormula.toPoly_bmod (φ ψ : BhFormula P Ω) :
    (φ.bmod ψ).toPoly = PolyFormula.bmod φ.toPoly ψ.toPoly := by rfl
@[simp] theorem BhFormula.toPoly_at (i : Ω) (φ : BhFormula P Ω) :
    (BhFormula.at i φ).toPoly = .at i φ.toPoly := by rfl
@[simp] theorem BhFormula.toPoly_bot :
    (BhFormula.bot : BhFormula P Ω).toPoly = PolyFormula.bot := by
  rw [BhFormula.bot_def, PolyFormula.bot_def]; rfl
@[simp] theorem BhFormula.toPoly_or (φ ψ : BhFormula P Ω) :
    (φ.or ψ).toPoly = PolyFormula.or φ.toPoly ψ.toPoly := by
  rw [BhFormula.or_def, PolyFormula.or_def]; rfl
@[simp] theorem BhFormula.toPoly_imp (φ ψ : BhFormula P Ω) :
    (φ.imp ψ).toPoly = PolyFormula.imp φ.toPoly ψ.toPoly := by
  rw [BhFormula.imp_def, PolyFormula.imp_def]; rfl
@[simp] theorem BhFormula.toPoly_iff (φ ψ : BhFormula P Ω) :
    (φ.iff ψ).toPoly = PolyFormula.iff φ.toPoly ψ.toPoly := by
  rw [BhFormula.iff_def, PolyFormula.iff_def]; simp
@[simp] theorem BhFormula.toPoly_conv (φ : BhFormula P Ω) :
    φ.conv.toPoly = PolyFormula.conv φ.toPoly := by
  rw [BhFormula.conv_def, PolyFormula.conv_def]; rfl

@[simp] theorem BhFormula.toPoly_isHybridAt (φ : BhFormula P Ω) : φ.toPoly.IsHybridAt := by
  induction φ <;> simp [*]

@[simp] theorem BhFormula.toPoly_isPure_iff (φ : BhFormula P Ω) : φ.toPoly.IsPure ↔ φ.IsPure := by
  induction φ <;> simp [*]

/-- Convert a formula in the $\mathcal{H}_\beta(@)$ fragment of `PolyFormula betaType P Ω` into
`BhFormula P Ω`. -/
def PolyFormula.toBh : (φ : PolyFormula betaType P Ω) → φ.IsHybridAt → BhFormula P Ω
  | .top, _ => .top
  | .var p, _ => .var p
  | .nom i, _ => .nom i
  | .neg φ, h => .neg (φ.toBh (PolyFormula.isHybridAt_neg.mp h))
  | .and φ ψ, h =>
      .and (φ.toBh (PolyFormula.isHybridAt_and.mp h).1)
        (ψ.toBh (PolyFormula.isHybridAt_and.mp h).2)
  | .modal _ args, h =>
      .bmod ((args 0).toBh (PolyFormula.isHybridAt_modal.mp h 0))
        ((args 1).toBh (PolyFormula.isHybridAt_modal.mp h 1))
  | .at i φ, h => .at i (φ.toBh (PolyFormula.isHybridAt_at.mp h))
  | .ex φ, h => False.elim (PolyFormula.isHybridAt_ex φ h)

@[simp] theorem PolyFormula.toPoly_toBh (φ : PolyFormula betaType P Ω) (h : φ.IsHybridAt) :
    (φ.toBh h).toPoly = φ := by
  induction φ with
  | top | var | nom => rfl
  | neg _ ih => simp [PolyFormula.toBh, ih]
  | and _ _ ih₁ ih₂ => simp [PolyFormula.toBh, ih₁, ih₂]
  | modal Δ args ih =>
      cases Δ; simp only [PolyFormula.toBh, BhFormula.toPoly_bmod, ih, PolyFormula.bmod_def]
      congr; funext j; rcases j with ⟨_ | _ | _, hj⟩ <;> [rfl; rfl; omega]
  | «at» _ _ ih => simp [PolyFormula.toBh, ih]
  | ex φ => exact False.elim (PolyFormula.isHybridAt_ex φ h)

@[simp] theorem BhFormula.toBh_toPoly (φ : BhFormula P Ω) (h : φ.toPoly.IsHybridAt) :
    φ.toPoly.toBh h = φ := by
  induction φ with
  | top | var | nom => rfl
  | neg _ ih => simp [PolyFormula.toBh, ih]
  | and _ _ ih₁ ih₂ => simp [PolyFormula.toBh, ih₁, ih₂]
  | bmod _ _ ih₁ ih₂ =>
      simp only [BhFormula.toPoly_bmod, PolyFormula.bmod_def, PolyFormula.toBh]; simp [ih₁, ih₂]
  | «at» _ _ ih => simp [PolyFormula.toBh, ih]

/-- Tarskian satisfaction of `φ.toPoly` on `Frame.ofBetweenness B` coincides with
`BhFormula.Satisfies`. -/
@[simp] theorem BhFormula.satisfies_toPoly_iff [Nonempty W] (B : W → W → W → Prop)
    (V : Valuation (Frame.ofBetweenness B) P Ω) (w : W) (φ : BhFormula P Ω) :
    PolyFormula.Satisfies ⟨Frame.ofBetweenness B, V⟩ w φ.toPoly ↔
      φ.Satisfies B V.propVal V.nomVal w := by
  induction φ generalizing w with
  | top | var | nom => simp
  | neg _ ih => simp [ih w]
  | and _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | bmod _ _ ih₁ ih₂ =>
      simp only [BhFormula.toPoly_bmod, PolyFormula.satisfies_bmod_ofBetweenness,
        BhFormula.satisfies_bmod, ih₁, ih₂]
      exact ⟨fun ⟨x, y, hb, hx, hy⟩ ↦ ⟨x, y, hx, hy, hb⟩,
        fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, hb, hx, hy⟩⟩
  | «at» i _ ih => simp [ih (V.nomVal i)]

/-- Frame validity of `φ.toPoly` on `Frame.ofBetweenness B` coincides with
`BhFormula.ValidOnFrame B`. -/
theorem BhFormula.validOnFrame_toPoly_iff [Nonempty W] (B : W → W → W → Prop)
    (φ : BhFormula P Ω) :
    Papers.arxiv_2410_20837.ValidOnFrame (Frame.ofBetweenness B) φ.toPoly ↔
      φ.ValidOnFrame B := by
  simp only [Papers.arxiv_2410_20837.validOnFrame_iff, BhFormula.satisfies_toPoly_iff,
    BhFormula.validOnFrame_iff]
  exact ⟨fun h pV nV w ↦ h ⟨pV, nV⟩ w, fun h V w ↦ h V.propVal V.nomVal w⟩

@[simp] theorem PolyFormula.satisfies_toBh_iff [Nonempty W] (B : W → W → W → Prop)
    (V : Valuation (Frame.ofBetweenness B) P Ω) (w : W) {φ : PolyFormula betaType P Ω}
    (h : φ.IsHybridAt) :
    (φ.toBh h).Satisfies B V.propVal V.nomVal w ↔
      PolyFormula.Satisfies ⟨Frame.ofBetweenness B, V⟩ w φ := by
  rw [← BhFormula.satisfies_toPoly_iff, PolyFormula.toPoly_toBh]

theorem PolyFormula.validOnFrame_toBh_iff [Nonempty W] (B : W → W → W → Prop)
    {φ : PolyFormula betaType P Ω} (h : φ.IsHybridAt) :
    (φ.toBh h).ValidOnFrame B ↔ ValidOnFrame (Frame.ofBetweenness B) φ := by
  rw [← BhFormula.validOnFrame_toPoly_iff, PolyFormula.toPoly_toBh]

end PolyBridge

/-! ### Frame invariance, soundness of `(HB1)`--`(HB8')`, and frame correspondence -/

section SoundnessAndCorrespondence

variable {P : Type u} {Ω : Type v} {W : Type w}

/-- Transport `BhFormula.Satisfies` across an isomorphism of ternary betweenness frames. -/
theorem BhFormula.satisfies_equiv_iff {W₁ : Type w₁} {W₂ : Type w₂}
    {B₁ : W₁ → W₁ → W₁ → Prop} {B₂ : W₂ → W₂ → W₂ → Prop} (e : W₁ ≃ W₂)
    (he : ∀ x y z : W₁, B₁ x y z ↔ B₂ (e x) (e y) (e z))
    (propVal : P → Set W₁) (nomVal : Ω → W₁) (w : W₁) (φ : BhFormula P Ω) :
    φ.Satisfies B₁ propVal nomVal w ↔
      φ.Satisfies B₂ (fun p ↦ { q : W₂ | e.symm q ∈ propVal p }) (fun i ↦ e (nomVal i)) (e w) := by
  induction φ generalizing w with
  | top => simp
  | var p => simp [Set.mem_ofPred_eq]
  | nom i => simp [e.injective.eq_iff]
  | neg _ ih => simp [ih w]
  | and _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | bmod _ _ ih₁ ih₂ =>
      simp only [BhFormula.satisfies_bmod]
      refine ⟨fun ⟨x, y, hx, hy, hb⟩ ↦
          ⟨e x, e y, (ih₁ x).mp hx, (ih₂ y).mp hy, (he x w y).mp hb⟩,
        fun ⟨x', y', hx', hy', hb'⟩ ↦ ⟨e.symm x', e.symm y',
          (ih₁ (e.symm x')).mpr (by simpa using hx'),
          (ih₂ (e.symm y')).mpr (by simpa using hy'),
          (he (e.symm x') w (e.symm y')).mpr (by simpa using hb')⟩⟩
  | «at» i _ ih => simpa using ih (nomVal i)

/-- Transport `BhFormula.ValidOnFrame` across an isomorphism of ternary betweenness frames. -/
theorem BhFormula.validOnFrame_equiv_iff {W₁ : Type w₁} {W₂ : Type w₂}
    {B₁ : W₁ → W₁ → W₁ → Prop} {B₂ : W₂ → W₂ → W₂ → Prop} (e : W₁ ≃ W₂)
    (he : ∀ x y z : W₁, B₁ x y z ↔ B₂ (e x) (e y) (e z)) (φ : BhFormula P Ω) :
    φ.ValidOnFrame B₁ ↔ φ.ValidOnFrame B₂ := by
  have he' : ∀ x y z : W₂, B₂ x y z ↔ B₁ (e.symm x) (e.symm y) (e.symm z) := fun x y z ↦ by
    simpa using (he (e.symm x) (e.symm y) (e.symm z)).symm
  simp only [BhFormula.validOnFrame_iff]
  refine ⟨fun h pV nV w ↦ ?_, fun h pV nV w ↦ ?_⟩
  · have h₁ := h (fun p ↦ { x | e x ∈ pV p }) (fun i ↦ e.symm (nV i)) (e.symm w)
    simpa [Set.mem_ofPred_eq] using (BhFormula.satisfies_equiv_iff e he _ _ (e.symm w) φ).mp h₁
  · have h₁ := h (fun p ↦ { y | e.symm y ∈ pV p }) (fun i ↦ e (nV i)) (e w)
    simpa [Set.mem_ofPred_eq] using (BhFormula.satisfies_equiv_iff e.symm he' _ _ (e w) φ).mp h₁

theorem validOnFrame_axHB1_of_isB1 {B : W → W → W → Prop} (h1 : IsB1 B) (i j k : Ω) :
    (BhFormula.axHB1 i j k : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB1_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_neg,
    BhFormula.satisfies_at, BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
  rintro ⟨_, _, rfl, rfl, hb⟩
  obtain ⟨hji, hjk, hik⟩ := (pairwiseDistinct_iff _ _ _).mp
    ((isB1_iff B).mp h1 (nV j) (nV i) (nV k) hb)
  exact ⟨hji.symm, hik, hjk.symm⟩

theorem validOnFrame_axHB2_of_isB2 {B : W → W → W → Prop} (h2 : IsB2 B) (i j : Ω) :
    (BhFormula.axHB2 i j : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB2_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
  rintro ⟨_, _, rfl, rfl, hb⟩
  exact ⟨nV j, nV i, rfl, rfl, (isB2_iff B).mp h2 _ _ _ hb⟩

theorem validOnFrame_axHB3_of_isB3 {B : W → W → W → Prop} (h3 : IsB3 B) (i j k : Ω) :
    (BhFormula.axHB3 i j k : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB3_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_neg, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
  rintro ⟨_, _, rfl, rfl, hb₁⟩ ⟨_, _, rfl, rfl, hb₂⟩
  exact (isB3_iff B).mp h3 _ _ _ hb₁ hb₂

theorem validOnFrame_axHB4_of_isB2_isB4 {B : W → W → W → Prop} (h2 : IsB2 B) (h4 : IsB4 B)
    (i j k l : Ω) : (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB4_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
  rintro ⟨⟨_, _, rfl, rfl, hb₁⟩, ⟨_, _, rfl, rfl, hb₂⟩⟩
  exact ⟨⟨_, _, rfl, rfl, (isB4_iff B).mp h4 _ _ _ _ hb₁ hb₂⟩,
    ⟨_, _, rfl, rfl, b4_prime_of_b2_b4 h2 h4 hb₁ hb₂⟩⟩

theorem validOnFrame_axHB5_of_isB2_isB4_isB5 {B : W → W → W → Prop} (h2 : IsB2 B) (h4 : IsB4 B)
    (h5 : IsB5 B) (i j k l : Ω) : (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB5_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
  rintro ⟨⟨_, _, rfl, rfl, hb₁⟩, ⟨_, _, rfl, rfl, hb₂⟩⟩
  have h2' := (isB2_iff B).mp h2
  have h1 : B (nV k) (nV j) (nV i) := h2' _ _ _ hb₁
  have h1' : B (nV j) (nV l) (nV i) := h2' _ _ _ hb₂
  exact ⟨⟨_, _, rfl, rfl, h2' _ _ _ (b5_prime_of_b2_b4_b5 h2 h4 h5 h1 h1')⟩,
    ⟨_, _, rfl, rfl, h2' _ _ _ ((isB5_iff B).mp h5 _ _ _ _ h1 h1')⟩⟩

theorem validOnFrame_axHB6_of_isB6 {B : W → W → W → Prop} (h6 : IsB6 B) (i j k : Ω) :
    (BhFormula.axHB6 i j k : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB6_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_or,
    BhFormula.satisfies_neg, BhFormula.satisfies_at, BhFormula.satisfies_bmod,
    BhFormula.satisfies_nom]
  rintro ⟨hij, hik, hkj⟩
  rcases (isB6_iff B).mp h6 (nV i) (nV j) (nV k)
      ((pairwiseDistinct_iff _ _ _).mpr ⟨hij, hik, Ne.symm hkj⟩) with h | h | h
  · exact Or.inl ⟨_, _, rfl, rfl, h⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩)
  · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, h⟩)

theorem validOnFrame_axHB7_of_isB7 {B : W → W → W → Prop} (h7 : IsB7 B) :
    (BhFormula.axHB7 : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB7_def, BhFormula.satisfies_bmod]
  obtain ⟨x, z, hb⟩ := (isB7_iff B).mp h7 w
  exact ⟨x, z, BhFormula.satisfies_top, BhFormula.satisfies_top, hb⟩

theorem IsLBWE.validOnFrame_axHB4 {B : W → W → W → Prop} (h : IsLBWE B) (i j k l : Ω) :
    (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B :=
  validOnFrame_axHB4_of_isB2_isB4 h.b2 h.b4 i j k l

theorem IsLBWE.validOnFrame_axHB5 {B : W → W → W → Prop} (h : IsLBWE B) (i j k l : Ω) :
    (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B :=
  validOnFrame_axHB5_of_isB2_isB4_isB5 h.b2 h.b4 h.b5 i j k l

/-- Every `DLBWE` frame validates the pure relative-density axiom `(HB8')`. -/
theorem IsDLBWE.validOnFrame_axHB8' {B : W → W → W → Prop} (h : IsDLBWE B) (i j : Ω) :
    (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB8'_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_conv, BhFormula.satisfies_bmod,
    BhFormula.satisfies_or, BhFormula.satisfies_nom]
  rintro ⟨_, _, rfl, rfl, hw⟩
  obtain ⟨hiw, _, hwj⟩ := (pairwiseDistinct_iff _ _ _).mp (h.distinct hw)
  obtain ⟨u, hu⟩ := (isB8_iff B).mp h.b8 (nV i) w hiw
  obtain ⟨v, hv⟩ := (isB8_iff B).mp h.b8 w (nV j) hwj
  have hiuj : B (nV i) u (nV j) := h.symm (h.b5_prime (h.symm hw) (h.symm hu))
  have huwj : B u w (nV j) := h.symm (h.innerTrans (h.symm hw) (h.symm hu))
  exact ⟨u, v, ⟨nV i, nV j, Or.inl rfl, Or.inr rfl, hiuj⟩,
    ⟨nV i, nV j, Or.inl rfl, Or.inr rfl, h.b5_prime hw hv⟩, h.innerTrans huwj hv⟩

/-- Soundness of `BhDerives Ax` on any `DLBWE` frame validating `Ax`. -/
theorem BhDerives.validOnFrame_of_isDLBWE {B : W → W → W → Prop} (hB : IsDLBWE B)
    {Ax : Set (BhFormula P Ω)} (hAx : ∀ ψ ∈ Ax, ψ.ValidOnFrame B)
    {φ : BhFormula P Ω} (hd : BhDerives Ax φ) : φ.ValidOnFrame B :=
  hd.validOnFrame_of_sound B (validOnFrame_axHB1_of_isB1 hB.b1) (validOnFrame_axHB2_of_isB2 hB.b2)
    (validOnFrame_axHB3_of_isB3 hB.b3) hB.toIsLBWE.validOnFrame_axHB4
    hB.toIsLBWE.validOnFrame_axHB5 (validOnFrame_axHB6_of_isB6 hB.b6)
    (validOnFrame_axHB7_of_isB7 hB.b7) hB.validOnFrame_axHB8' hAx

/-- Soundness of `Bh` on every `DLBWE` frame. -/
theorem BhProvable.validOnFrame_of_isDLBWE {B : W → W → W → Prop} (hB : IsDLBWE B)
    {φ : BhFormula P Ω} (hd : BhProvable φ) : φ.ValidOnFrame B :=
  BhDerives.validOnFrame_of_isDLBWE hB (fun _ h ↦ False.elim h) ((bhProvable_iff φ).mp hd)

/-- Syntactic consistency of `Bh`: falsum is not provable in `Bh`. -/
theorem not_bhProvable_bot : ¬ BhProvable (BhFormula.bot : BhFormula P Ω) := fun hbot ↦
  BhFormula.satisfies_bot ((BhFormula.validOnFrame_iff _ _).mp
    (hbot.validOnFrame_of_isDLBWE (isDLBWE_betweenOfLt (W := ℚ)))
    (fun _ ↦ ∅) (fun _ ↦ (0 : ℚ)) (0 : ℚ))

/-- Extending an injection on a finite set `s₁` to `s₁ ∪ s₂` with values in an infinite type. -/
private theorem exists_injOn_union_of_finite {α β : Type*} [Infinite α]
    {s₁ s₂ : Set β} (hs₁ : s₁.Finite) (hs₂ : s₂.Finite) {g : β → α} (hg : Set.InjOn g s₁) :
    ∃ g' : β → α, (∀ x ∈ s₁, g' x = g x) ∧ Set.InjOn g' (s₁ ∪ s₂) := by
  classical
  induction s₂, hs₂ using Set.Finite.induction_on with
  | empty => exact ⟨g, fun _ _ ↦ rfl, by simpa using hg⟩
  | @insert x t hx ht ih =>
      obtain ⟨g₀, hg₀_eq, hg₀_inj⟩ := ih
      by_cases hxs₁ : x ∈ s₁
      · have hunion : s₁ ∪ insert x t = s₁ ∪ t := by
          ext y; simp only [Set.mem_union, Set.mem_insert_iff]
          exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun e ↦ Or.inl (e ▸ hxs₁)) Or.inr),
            fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h'))⟩
        exact ⟨g₀, hg₀_eq, hunion ▸ hg₀_inj⟩
      · obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff ((hs₁.union ht).image g₀)).nonempty
        refine ⟨fun y ↦ if y = x then a else g₀ y, fun y hy ↦ ?_, fun y hy z hz hyz ↦ ?_⟩
        · have hyx : y ≠ x := fun h ↦ hxs₁ (h ▸ hy)
          dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx]; exact hg₀_eq y hy
        · have hy' : y = x ∨ y ∈ s₁ ∪ t := by
            simpa [Set.mem_union, Set.mem_insert_iff, or_left_comm, or_assoc] using hy
          have hz' : z = x ∨ z ∈ s₁ ∪ t := by
            simpa [Set.mem_union, Set.mem_insert_iff, or_left_comm, or_assoc] using hz
          rcases hy' with hy_eq | hyt <;> rcases hz' with hz_eq | hzt
          · exact hy_eq.trans hz_eq.symm
          · have hzx : z ≠ x := fun h ↦ (h ▸ hzt).elim hxs₁ hx
            simp only [hy_eq, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hzx] at hyz
            exact False.elim (ha.2 ⟨z, hzt, hyz.symm⟩)
          · have hyx : y ≠ x := fun h ↦ (h ▸ hyt).elim hxs₁ hx
            simp only [hz_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hyx, ↓reduceIte] at hyz
            exact False.elim (ha.2 ⟨y, hyt, hyz⟩)
          · have hyx : y ≠ x := fun h ↦ (h ▸ hyt).elim hxs₁ hx
            have hzx : z ≠ x := fun h ↦ (h ▸ hzt).elim hxs₁ hx
            simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
              ite_eq_right_iff.mpr fun h ↦ absurd h hzx] at hyz
            exact hg₀_inj hyt hzt hyz

private theorem exists_injOn_of_finite' {α β : Type*} [Infinite α]
    {s : Set β} (hs : s.Finite) : ∃ g : β → α, Set.InjOn g s := by
  classical
  obtain ⟨g, _, hg⟩ := exists_injOn_union_of_finite (α := α) (s₁ := ∅) Set.finite_empty hs
    (g := fun _ ↦ Classical.arbitrary α) (Set.injOn_empty _)
  exact ⟨g, by simpa using hg⟩

/-- Any nonempty ternary frame validating `(HB1)`--`(HB7)` over an infinite nominal supply is an
`LBWE` frame. -/
theorem isLBWE_of_validOnFrame_axHB (P : Type u) (Ω : Type v) [Infinite Ω]
    [Nonempty W] {B : W → W → W → Prop}
    (h1 : ∀ i j k : Ω, (BhFormula.axHB1 i j k : BhFormula P Ω).ValidOnFrame B)
    (h2 : ∀ i j : Ω, (BhFormula.axHB2 i j : BhFormula P Ω).ValidOnFrame B)
    (h3 : ∀ i j k : Ω, (BhFormula.axHB3 i j k : BhFormula P Ω).ValidOnFrame B)
    (h4 : ∀ i j k l : Ω, (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B)
    (h5 : ∀ i j k l : Ω, (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B)
    (h6 : ∀ i j k : Ω, (BhFormula.axHB6 i j k : BhFormula P Ω).ValidOnFrame B)
    (h7 : (BhFormula.axHB7 : BhFormula P Ω).ValidOnFrame B) : IsLBWE B := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨f, hf_univ⟩ := exists_injOn_of_finite' (α := Ω) (Set.finite_univ (α := Fin 4))
  have hf : Function.Injective f := fun a b hab ↦ hf_univ trivial trivial hab
  let pV : P → Set W := fun _ ↦ ∅
  let mkVal (x₀ x₁ x₂ x₃ : W) : Ω → W := fun m ↦
    if m = f 0 then x₀ else if m = f 1 then x₁ else if m = f 2 then x₂
      else if m = f 3 then x₃ else w₀
  have hmk0 (x₀ x₁ x₂ x₃ : W) : mkVal x₀ x₁ x₂ x₃ (f 0) = x₀ := by simp [mkVal]
  have hmk1 (x₀ x₁ x₂ x₃ : W) : mkVal x₀ x₁ x₂ x₃ (f 1) = x₁ := by simp [mkVal, hf.eq_iff]
  have hmk2 (x₀ x₁ x₂ x₃ : W) : mkVal x₀ x₁ x₂ x₃ (f 2) = x₂ := by simp [mkVal, hf.eq_iff]
  have hmk3 (x₀ x₁ x₂ x₃ : W) : mkVal x₀ x₁ x₂ x₃ (f 3) = x₃ := by simp [mkVal, hf.eq_iff]
  have hb2 : IsB2 B := by
    rw [isB2_iff]; intro x y z hxyz
    have hv := (BhFormula.validOnFrame_iff _ _).mp (h2 (f 0) (f 1)) pV (mkVal x z w₀ w₀) y
    rw [BhFormula.axHB2_def] at hv
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_bmod, BhFormula.satisfies_nom,
      hmk0, hmk1] at hv
    rcases hv ⟨x, z, rfl, rfl, hxyz⟩ with ⟨_, _, rfl, rfl, hzyx⟩; exact hzyx
  refine ⟨?_, hb2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isB1_iff]; intro x y z hxyz
    have hv := (BhFormula.validOnFrame_iff _ _).mp (h1 (f 0) (f 1) (f 2)) pV (mkVal y x z w₀) w₀
    rw [BhFormula.axHB1_def] at hv
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_neg,
      BhFormula.satisfies_at, BhFormula.satisfies_bmod, BhFormula.satisfies_nom,
      hmk0, hmk1, hmk2] at hv
    obtain ⟨hyx, hyz, hzx⟩ := hv ⟨x, z, rfl, rfl, hxyz⟩
    exact (pairwiseDistinct_iff _ _ _).mpr ⟨Ne.symm hyx, Ne.symm hzx, hyz⟩
  · rw [isB3_iff]; intro x y z hxyz hxz
    have hv := (BhFormula.validOnFrame_iff _ _).mp (h3 (f 0) (f 1) (f 2)) pV (mkVal x y z w₀) w₀
    rw [BhFormula.axHB3_def] at hv
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_neg, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hmk0, hmk1, hmk2] at hv
    exact hv ⟨x, z, rfl, rfl, hxyz⟩ ⟨x, y, rfl, rfl, hxz⟩
  · rw [isB4_iff]; intro x y z u hxyz hyzu
    have hv := (BhFormula.validOnFrame_iff _ _).mp (h4 (f 0) (f 1) (f 2) (f 3))
      pV (mkVal x y z u) w₀
    rw [BhFormula.axHB4_def] at hv
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hmk0, hmk1, hmk2, hmk3] at hv
    rcases (hv ⟨⟨x, z, rfl, rfl, hxyz⟩, ⟨y, u, rfl, rfl, hyzu⟩⟩).1 with ⟨_, _, rfl, rfl, hxyu⟩
    exact hxyu
  · rw [isB5_iff]; intro x y z u hxyz hyuz
    have hb2' := (isB2_iff B).mp hb2
    have hv := (BhFormula.validOnFrame_iff _ _).mp (h5 (f 0) (f 1) (f 2) (f 3))
      pV (mkVal z y x u) w₀
    rw [BhFormula.axHB5_def] at hv
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hmk0, hmk1, hmk2, hmk3] at hv
    rcases (hv ⟨⟨z, x, rfl, rfl, hb2' _ _ _ hxyz⟩, ⟨z, y, rfl, rfl, hb2' _ _ _ hyuz⟩⟩).2 with
      ⟨_, _, rfl, rfl, huyx⟩
    exact hb2' _ _ _ huyx
  · rw [isB6_iff]; intro x y z hpd
    obtain ⟨hxy, hxz, hyz⟩ := (pairwiseDistinct_iff _ _ _).mp hpd
    have hv := (BhFormula.validOnFrame_iff _ _).mp (h6 (f 0) (f 1) (f 2)) pV (mkVal x y z w₀) w₀
    rw [BhFormula.axHB6_def] at hv
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_or,
      BhFormula.satisfies_neg, BhFormula.satisfies_at, BhFormula.satisfies_bmod,
      BhFormula.satisfies_nom, hmk0, hmk1, hmk2] at hv
    rcases hv ⟨hxy, hxz, hyz.symm⟩ with
      ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [isB7_iff]; intro y
    have hv := (BhFormula.validOnFrame_iff _ _).mp h7 pV (fun _ ↦ y) y
    rw [BhFormula.axHB7_def, BhFormula.satisfies_bmod] at hv
    rcases hv with ⟨x, z, _, _, hxyz⟩; exact ⟨x, z, hxyz⟩

/-- Relative density correspondence: an `LBWE` frame validating `(HB8')` over an infinite nominal
supply satisfies `(B8)` and hence belongs to `DLBWE`. -/
theorem isB8_of_isLBWE_of_validOnFrame_axHB8' (P : Type u) (Ω : Type v) [Infinite Ω]
    {B : W → W → W → Prop} (hLBWE : IsLBWE B)
    (h8 : ∀ i j : Ω, (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B) : IsB8 B := by
  classical
  obtain ⟨f, hf_univ⟩ := exists_injOn_of_finite' (α := Ω) (Set.finite_univ (α := Fin 2))
  have hf : Function.Injective f := fun a b hab ↦ hf_univ trivial trivial hab
  rw [isB8_iff]; intro x z hxz; by_contra hno
  obtain ⟨t, hxzt⟩ := hLBWE.exists_to_one_side_right hxz.symm
  let nV : Ω → W := fun m ↦ if m = f 0 then x else t
  have hn0 : nV (f 0) = x := by simp [nV]
  have hn1 : nV (f 1) = t := by simp [nV, hf.eq_iff]
  have hv := (BhFormula.validOnFrame_iff _ _).mp (h8 (f 0) (f 1)) (fun _ ↦ ∅) nV z
  rw [BhFormula.axHB8'_def] at hv
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_conv, BhFormula.satisfies_bmod,
    BhFormula.satisfies_or, BhFormula.satisfies_nom, hn0, hn1] at hv
  obtain ⟨u, v, hu_conv, hv_conv, huzv⟩ := hv ⟨x, t, rfl, rfl, hxzt⟩
  have hconv_btwn : ∀ {s : W},
      (∃ a b : W, (a = x ∨ a = t) ∧ (b = x ∨ b = t) ∧ B a s b) → B x s t := by
    rintro s ⟨a, b, rfl | rfl, rfl | rfl, hasb⟩
    · exact False.elim (((pairwiseDistinct_iff _ _ _).mp (hLBWE.distinct hasb)).2.1 rfl)
    · exact hasb
    · exact hLBWE.symm hasb
    · exact False.elim (((pairwiseDistinct_iff _ _ _).mp (hLBWE.distinct hasb)).2.1 rfl)
  have hside : ∀ {s : W}, B x s t → s ≠ z → B x z s := by
    intro s hxst hsz
    have hxs : x ≠ s := ((pairwiseDistinct_iff _ _ _).mp (hLBWE.distinct hxst)).1
    rcases hLBWE.linear ((pairwiseDistinct_iff _ _ _).mpr ⟨hxs, hxz, hsz⟩) with h1 | h1 | h1
    · exact False.elim (hno ⟨s, h1⟩)
    · exact h1
    · exact False.elim (hLBWE.asym (hLBWE.symm hxst) (hLBWE.symm (hLBWE.outerTrans h1 hxzt)))
  obtain ⟨huz, huv, hvz⟩ := (pairwiseDistinct_iff _ _ _).mp (hLBWE.distinct huzv)
  rcases hLBWE.proj_right (hside (hconv_btwn hu_conv) huz)
      (hside (hconv_btwn hv_conv) hvz.symm) with rfl | hzvu | hzuv
  · exact huv rfl
  · exact hLBWE.asym huzv (hLBWE.symm hzvu)
  · exact hLBWE.asym (hLBWE.symm huzv) (hLBWE.symm hzuv)

/-- Any nonempty ternary frame validating `(HB1)`--`(HB8')` over an infinite nominal supply is a
`DLBWE` frame. -/
theorem isDLBWE_of_validOnFrame_axHB (P : Type u) (Ω : Type v) [Infinite Ω]
    [Nonempty W] {B : W → W → W → Prop}
    (h1 : ∀ i j k : Ω, (BhFormula.axHB1 i j k : BhFormula P Ω).ValidOnFrame B)
    (h2 : ∀ i j : Ω, (BhFormula.axHB2 i j : BhFormula P Ω).ValidOnFrame B)
    (h3 : ∀ i j k : Ω, (BhFormula.axHB3 i j k : BhFormula P Ω).ValidOnFrame B)
    (h4 : ∀ i j k l : Ω, (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B)
    (h5 : ∀ i j k l : Ω, (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B)
    (h6 : ∀ i j k : Ω, (BhFormula.axHB6 i j k : BhFormula P Ω).ValidOnFrame B)
    (h7 : (BhFormula.axHB7 : BhFormula P Ω).ValidOnFrame B)
    (h8 : ∀ i j : Ω, (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B) : IsDLBWE B :=
  let hLBWE := isLBWE_of_validOnFrame_axHB P Ω h1 h2 h3 h4 h5 h6 h7
  ⟨hLBWE, isB8_of_isLBWE_of_validOnFrame_axHB8' P Ω hLBWE h8⟩

end SoundnessAndCorrespondence

/-! ### Nominal expansion and consistency preservation -/

section NominalExpansion

variable {P : Type u} {Ω : Type v} {Ω' : Type v'}

@[simp] theorem BhFormula.mapNom_bot (f : Ω → Ω') :
    (BhFormula.bot : BhFormula P Ω).mapNom f = BhFormula.bot := by simp [BhFormula.bot_def]
@[simp] theorem BhFormula.mapNom_or (f : Ω → Ω') (φ ψ : BhFormula P Ω) :
    (φ.or ψ).mapNom f = (φ.mapNom f).or (ψ.mapNom f) := by simp [BhFormula.or_def]
@[simp] theorem BhFormula.mapNom_imp (f : Ω → Ω') (φ ψ : BhFormula P Ω) :
    (φ.imp ψ).mapNom f = (φ.mapNom f).imp (ψ.mapNom f) := by simp [BhFormula.imp_def]
@[simp] theorem BhFormula.mapNom_iff (f : Ω → Ω') (φ ψ : BhFormula P Ω) :
    (φ.iff ψ).mapNom f = (φ.mapNom f).iff (ψ.mapNom f) := by simp [BhFormula.iff_def]
@[simp] theorem BhFormula.mapNom_nec (f : Ω → Ω') (φ ψ : BhFormula P Ω) :
    (BhFormula.nec φ ψ).mapNom f = BhFormula.nec (φ.mapNom f) (ψ.mapNom f) := by
  simp [BhFormula.nec_def]
@[simp] theorem BhFormula.mapNom_conv (f : Ω → Ω') (φ : BhFormula P Ω) :
    φ.conv.mapNom f = (φ.mapNom f).conv := by simp [BhFormula.conv_def]
@[simp] theorem BhFormula.mapNom_axHB1 (f : Ω → Ω') (i j k : Ω) :
    (BhFormula.axHB1 i j k : BhFormula P Ω).mapNom f = BhFormula.axHB1 (f i) (f j) (f k) := by
  simp [BhFormula.axHB1_def]
@[simp] theorem BhFormula.mapNom_axHB2 (f : Ω → Ω') (i j : Ω) :
    (BhFormula.axHB2 i j : BhFormula P Ω).mapNom f = BhFormula.axHB2 (f i) (f j) := by
  simp [BhFormula.axHB2_def]
@[simp] theorem BhFormula.mapNom_axHB3 (f : Ω → Ω') (i j k : Ω) :
    (BhFormula.axHB3 i j k : BhFormula P Ω).mapNom f = BhFormula.axHB3 (f i) (f j) (f k) := by
  simp [BhFormula.axHB3_def]
@[simp] theorem BhFormula.mapNom_axHB4 (f : Ω → Ω') (i j k l : Ω) :
    (BhFormula.axHB4 i j k l : BhFormula P Ω).mapNom f =
      BhFormula.axHB4 (f i) (f j) (f k) (f l) := by simp [BhFormula.axHB4_def]
@[simp] theorem BhFormula.mapNom_axHB5 (f : Ω → Ω') (i j k l : Ω) :
    (BhFormula.axHB5 i j k l : BhFormula P Ω).mapNom f =
      BhFormula.axHB5 (f i) (f j) (f k) (f l) := by simp [BhFormula.axHB5_def]
@[simp] theorem BhFormula.mapNom_axHB6 (f : Ω → Ω') (i j k : Ω) :
    (BhFormula.axHB6 i j k : BhFormula P Ω).mapNom f = BhFormula.axHB6 (f i) (f j) (f k) := by
  simp [BhFormula.axHB6_def]
@[simp] theorem BhFormula.mapNom_axHB7 (f : Ω → Ω') :
    (BhFormula.axHB7 : BhFormula P Ω).mapNom f = BhFormula.axHB7 := by simp [BhFormula.axHB7_def]
@[simp] theorem BhFormula.mapNom_axHB8' (f : Ω → Ω') (i j : Ω) :
    (BhFormula.axHB8' i j : BhFormula P Ω).mapNom f = BhFormula.axHB8' (f i) (f j) := by
  simp [BhFormula.axHB8'_def]

@[simp] theorem BhFormula.mapNom_conjList (f : Ω → Ω') (l : List (BhFormula P Ω)) :
    (BhFormula.conjList l).mapNom f = BhFormula.conjList (l.map (BhFormula.mapNom f)) := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

@[simp] theorem BhFormula.mapNom_id (φ : BhFormula P Ω) : φ.mapNom id = φ := by
  induction φ <;> simp [*]

theorem BhFormula.mapNom_mapNom {Ω₂ : Type w} (f : Ω → Ω') (g : Ω' → Ω₂) (φ : BhFormula P Ω) :
    (φ.mapNom f).mapNom g = φ.mapNom (g ∘ f) := by
  induction φ <;> simp [*]

theorem BhFormula.mapNom_congr {φ : BhFormula P Ω} {f₁ f₂ : Ω → Ω'}
    (h : ∀ i : Ω, φ.occursNom i → f₁ i = f₂ i) : φ.mapNom f₁ = φ.mapNom f₂ := by
  induction φ with
  | top | var => simp
  | nom i => simp [h i ((BhFormula.occursNom_nom i i).mpr rfl)]
  | neg ψ ih => simp [ih fun i hi ↦ h i ((BhFormula.occursNom_neg i ψ).mpr hi)]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp [ih₁ fun i hi ↦ h i ((BhFormula.occursNom_and i ψ₁ ψ₂).mpr (Or.inl hi)),
        ih₂ fun i hi ↦ h i ((BhFormula.occursNom_and i ψ₁ ψ₂).mpr (Or.inr hi))]
  | bmod ψ₁ ψ₂ ih₁ ih₂ =>
      simp [ih₁ fun i hi ↦ h i ((BhFormula.occursNom_bmod i ψ₁ ψ₂).mpr (Or.inl hi)),
        ih₂ fun i hi ↦ h i ((BhFormula.occursNom_bmod i ψ₁ ψ₂).mpr (Or.inr hi))]
  | «at» j ψ ih =>
      simp [h j ((BhFormula.occursNom_at j j ψ).mpr (Or.inl rfl)),
        ih fun i hi ↦ h i ((BhFormula.occursNom_at i j ψ).mpr (Or.inr hi))]

theorem BhFormula.mapNom_eq_of_not_occursNom {φ : BhFormula P Ω}
    (h : ∀ i : Ω, ¬ φ.occursNom i) (f : Ω → Ω) : φ.mapNom f = φ :=
  (BhFormula.mapNom_congr fun i hi ↦ False.elim (h i hi)).trans φ.mapNom_id

@[simp] theorem BhFormula.occursNom_mapNom_iff {φ : BhFormula P Ω} {f : Ω → Ω'} {j : Ω'} :
    (φ.mapNom f).occursNom j ↔ ∃ i : Ω, φ.occursNom i ∧ j = f i := by
  induction φ with
  | top | var | nom => simp
  | neg _ ih => simpa using ih
  | and _ _ ih₁ ih₂ =>
      simp only [BhFormula.mapNom_and, BhFormula.occursNom_and, ih₁, ih₂]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, he⟩ ↦ ⟨i, Or.inl hi, he⟩)
          (fun ⟨i, hi, he⟩ ↦ ⟨i, Or.inr hi, he⟩),
        fun ⟨i, hi, he⟩ ↦ hi.elim (fun h₁ ↦ Or.inl ⟨i, h₁, he⟩) (fun h₂ ↦ Or.inr ⟨i, h₂, he⟩)⟩
  | bmod _ _ ih₁ ih₂ =>
      simp only [BhFormula.mapNom_bmod, BhFormula.occursNom_bmod, ih₁, ih₂]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, he⟩ ↦ ⟨i, Or.inl hi, he⟩)
          (fun ⟨i, hi, he⟩ ↦ ⟨i, Or.inr hi, he⟩),
        fun ⟨i, hi, he⟩ ↦ hi.elim (fun h₁ ↦ Or.inl ⟨i, h₁, he⟩) (fun h₂ ↦ Or.inr ⟨i, h₂, he⟩)⟩
  | «at» i _ ih =>
      simp only [BhFormula.mapNom_at, BhFormula.occursNom_at, ih]
      exact ⟨fun h ↦ h.elim (fun he ↦ ⟨i, Or.inl rfl, he⟩)
          (fun ⟨k, hk, he⟩ ↦ ⟨k, Or.inr hk, he⟩),
        fun ⟨k, hk, he⟩ ↦ hk.elim (fun hik ↦ Or.inl (hik ▸ he))
          (fun hk' ↦ Or.inr ⟨k, hk', he⟩)⟩

/-- Every `BhFormula` contains only finitely many nominals. -/
theorem BhFormula.finite_occursNom (φ : BhFormula P Ω) : { i : Ω | φ.occursNom i }.Finite := by
  induction φ with
  | top | var => simp [show { i : Ω | False } = ∅ by ext; simp]
  | nom j => simp [BhFormula.occursNom_nom, show { i : Ω | i = j } = {j} by ext; simp]
  | neg _ ih => simpa using ih
  | and _ _ ih₁ ih₂ => simpa [Set.ofPred_or] using ih₁.union ih₂
  | bmod _ _ ih₁ ih₂ => simpa [Set.ofPred_or] using ih₁.union ih₂
  | «at» j _ ih =>
      simpa [Set.ofPred_or, show { i : Ω | i = j } = {j} by ext; simp] using
        (Set.finite_singleton j).union ih

@[simp] theorem BhFormula.not_occursNom_axD (p₀ q₀ : P) (i : Ω) :
    ¬ (BhFormula.axD p₀ q₀ : BhFormula P Ω).occursNom i := by
  rw [BhFormula.axD_def, BhFormula.axDFormula_def]
  simp [BhFormula.imp_def, BhFormula.or_def, BhFormula.conv_def, BhFormula.exAbbr_def,
    BhFormula.allAbbr_def]

@[simp] theorem BhFormula.mapNom_axD (f : Ω → Ω') (p₀ q₀ : P) :
    (BhFormula.axD p₀ q₀ : BhFormula P Ω).mapNom f = BhFormula.axD p₀ q₀ := by
  rw [BhFormula.axD_def, BhFormula.axDFormula_def, BhFormula.axD_def, BhFormula.axDFormula_def]
  simp [BhFormula.exAbbr_def, BhFormula.allAbbr_def]

@[simp] theorem image_mapNom_bhAx (f : Ω → Ω') :
    BhFormula.mapNom f '' (BhAx : Set (BhFormula P Ω)) = BhAx := by simp [bhAx_def]

@[simp] theorem image_mapNom_bhpAx (f : Ω → Ω') (p₀ q₀ : P) :
    BhFormula.mapNom f '' (BhpAx p₀ q₀ : Set (BhFormula P Ω)) = BhpAx p₀ q₀ := by simp [bhpAx_def]

private theorem isPropositionalTautology_mapNom {φ : BhFormula P Ω}
    (hφ : φ.IsPropositionalTautology) (f : Ω → Ω') : (φ.mapNom f).IsPropositionalTautology := by
  rw [BhFormula.isPropositionalTautology_iff] at hφ ⊢; intro v
  have hiff : ∀ ψ : BhFormula P Ω,
      BhFormula.propEval v (ψ.mapNom f) ↔ BhFormula.propEval (fun χ ↦ v (χ.mapNom f)) ψ := by
    intro ψ; induction ψ with
    | top | var | nom | bmod | «at» => simp
    | neg _ ih => simp [ih]
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  exact (hiff φ).mpr (hφ _)

private theorem subst_mapNom_eq (φ : BhFormula P Ω') (σP : P → BhFormula P Ω') (σΩ : Ω' → Ω')
    (g₀ g : Ω' → Ω) (τΩ : Ω → Ω) (hτ : ∀ x : Ω', φ.occursNom x → τΩ (g₀ x) = g (σΩ x)) :
    (φ.mapNom g₀).subst (fun p ↦ (σP p).mapNom g) τΩ = (φ.subst σP σΩ).mapNom g := by
  induction φ with
  | top | var => simp
  | nom x => simp [hτ x ((BhFormula.occursNom_nom x x).mpr rfl)]
  | neg ψ ih => simp [ih fun x hx ↦ hτ x ((BhFormula.occursNom_neg x ψ).mpr hx)]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp [ih₁ fun x hx ↦ hτ x ((BhFormula.occursNom_and x ψ₁ ψ₂).mpr (Or.inl hx)),
        ih₂ fun x hx ↦ hτ x ((BhFormula.occursNom_and x ψ₁ ψ₂).mpr (Or.inr hx))]
  | bmod ψ₁ ψ₂ ih₁ ih₂ =>
      simp [ih₁ fun x hx ↦ hτ x ((BhFormula.occursNom_bmod x ψ₁ ψ₂).mpr (Or.inl hx)),
        ih₂ fun x hx ↦ hτ x ((BhFormula.occursNom_bmod x ψ₁ ψ₂).mpr (Or.inr hx))]
  | «at» x ψ ih =>
      simp [hτ x ((BhFormula.occursNom_at x x ψ).mpr (Or.inl rfl)),
        ih fun y hy ↦ hτ y ((BhFormula.occursNom_at y x ψ).mpr (Or.inr hy))]

/-- Any proof in the expanded nominal language `Ω ⊕ Ω'` pulls back to `Ω` along any map `g`
injective on the nominals of the conclusion, whenever `[Infinite Ω]` and `Ax` is nominal-free. -/
theorem BhDerives.mapNom_of_mapNom_inl [Infinite Ω] {Ax : Set (BhFormula P Ω)}
    (hAx : ∀ χ ∈ Ax, ∀ i : Ω, ¬ χ.occursNom i) {ψ : BhFormula P (Ω ⊕ Ω')}
    (hd : BhDerives (BhFormula.mapNom Sum.inl '' Ax) ψ)
    {g : Ω ⊕ Ω' → Ω} (hg : Set.InjOn g { x | ψ.occursNom x }) :
    BhDerives Ax (ψ.mapNom g) := by
  classical
  induction hd generalizing g with
  | ct h => exact BhDerives.ct (isPropositionalTautology_mapNom h g)
  | dual φ χ => simpa using BhDerives.dual (φ.mapNom g) (χ.mapNom g)
  | k1 φ χ θ => simpa using BhDerives.k1 (φ.mapNom g) (χ.mapNom g) (θ.mapNom g)
  | k2 χ φ θ => simpa using BhDerives.k2 (χ.mapNom g) (φ.mapNom g) (θ.mapNom g)
  | kAt i φ χ => simpa using BhDerives.kAt (g i) (φ.mapNom g) (χ.mapNom g)
  | selfdual i φ => simpa using BhDerives.selfdual (g i) (φ.mapNom g)
  | ref i => simpa using BhDerives.ref (g i)
  | intro i φ => simpa using BhDerives.intro (g i) (φ.mapNom g)
  | back1 i φ χ => simpa using BhDerives.back1 (g i) (φ.mapNom g) (χ.mapNom g)
  | back2 i φ χ => simpa using BhDerives.back2 (g i) (φ.mapNom g) (χ.mapNom g)
  | agree i j φ => simpa using BhDerives.agree (g i) (g j) (φ.mapNom g)
  | sym i j => simpa using BhDerives.sym (g i) (g j)
  | nom i j φ => simpa using BhDerives.nom (g i) (g j) (φ.mapNom g)
  | hb1 i j k => simpa using BhDerives.hb1 (g i) (g j) (g k)
  | hb2 i j => simpa using BhDerives.hb2 (g i) (g j)
  | hb3 i j k => simpa using BhDerives.hb3 (g i) (g j) (g k)
  | hb4 i j k l => simpa using BhDerives.hb4 (g i) (g j) (g k) (g l)
  | hb5 i j k l => simpa using BhDerives.hb5 (g i) (g j) (g k) (g l)
  | hb6 i j k => simpa using BhDerives.hb6 (g i) (g j) (g k)
  | hb7 => simpa using BhDerives.hb7
  | hb8' i j => simpa using BhDerives.hb8' (g i) (g j)
  | extra hmem =>
      rcases hmem with ⟨χ, hχ, rfl⟩
      rw [BhFormula.mapNom_mapNom, BhFormula.mapNom_eq_of_not_occursNom (hAx χ hχ)]
      exact BhDerives.extra hχ
  | @mp φ χ _ _ ih₁ ih₂ =>
      obtain ⟨g', hg'_eq, hg'_inj⟩ := exists_injOn_union_of_finite
        χ.finite_occursNom φ.finite_occursNom hg
      have himp : Set.InjOn g' { x | (φ.imp χ).occursNom x } := hg'_inj.mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, BhFormula.imp_def, BhFormula.occursNom_neg,
          BhFormula.occursNom_and] at hx; exact hx.symm
      have himp_der : BhDerives Ax ((φ.mapNom g').imp (χ.mapNom g')) := by simpa using ih₁ himp
      rw [← BhFormula.mapNom_congr (φ := χ) fun x hx ↦ hg'_eq x hx]
      exact BhDerives.mp himp_der (ih₂ (hg'_inj.mono fun _ hx ↦ Or.inr hx))
  | @nec1 φ χ _ ih =>
      simpa using BhDerives.nec1 (χ.mapNom g) (ih (hg.mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, BhFormula.nec_def, BhFormula.occursNom_neg,
          BhFormula.occursNom_bmod] at hx ⊢; exact Or.inl hx))
  | @nec2 φ χ _ ih =>
      simpa using BhDerives.nec2 (φ.mapNom g) (ih (hg.mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, BhFormula.nec_def, BhFormula.occursNom_neg,
          BhFormula.occursNom_bmod] at hx ⊢; exact Or.inr hx))
  | @necAt i φ _ ih =>
      simpa using BhDerives.necAt (g i) (ih (hg.mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, BhFormula.occursNom_at] at hx ⊢; exact Or.inr hx))
  | @subst φ σP σΩ _ ih =>
      obtain ⟨g₀, hg₀⟩ := exists_injOn_of_finite' (α := Ω) φ.finite_occursNom
      let τΩ : Ω → Ω := fun a ↦
        if h : ∃ x, φ.occursNom x ∧ g₀ x = a then g (σΩ h.choose) else a
      have hτ : ∀ x, φ.occursNom x → τΩ (g₀ x) = g (σΩ x) := fun x hx ↦ by
        have hex : ∃ y, φ.occursNom y ∧ g₀ y = g₀ x := ⟨x, hx, rfl⟩
        simp only [τΩ, hex, ↓reduceDIte]
        exact congrArg (g ∘ σΩ) (hg₀ hex.choose_spec.1 hx hex.choose_spec.2)
      rw [← subst_mapNom_eq φ σP σΩ g₀ g τΩ hτ]
      exact BhDerives.subst (fun p ↦ (σP p).mapNom g) τΩ (ih hg₀)
  | @name i θ hnot _ ih =>
      obtain ⟨g', hg'_eq, hg'_inj⟩ := exists_injOn_union_of_finite
        θ.finite_occursNom (Set.finite_singleton i) hg
      have himp : Set.InjOn g' { x | ((BhFormula.nom i).imp θ).occursNom x } :=
        hg'_inj.mono fun x hx ↦ by
          simp only [Set.mem_ofPred_eq, BhFormula.imp_def, BhFormula.occursNom_neg,
            BhFormula.occursNom_and, BhFormula.occursNom_nom] at hx
          exact hx.elim (fun hxi ↦ Or.inr (Set.mem_singleton_iff.mpr hxi)) Or.inl
      have hθ_eq : θ.mapNom g' = θ.mapNom g := BhFormula.mapNom_congr fun x hx ↦ hg'_eq x hx
      have hnot' : ¬ (θ.mapNom g).occursNom (g' i) := by
        rw [BhFormula.occursNom_mapNom_iff]; rintro ⟨x, hx, hgi⟩
        exact hnot (hg'_inj (Or.inr (Set.mem_singleton i)) (Or.inl hx)
          (hgi.trans (hg'_eq x hx).symm) ▸ hx)
      exact BhDerives.name (g' i) hnot' (by simpa [hθ_eq] using ih himp)
  | @paste i j k φ χ θ hij hik hjk hjφ hkφ hjχ hkχ hjθ hkθ _ ih =>
      let s₁ : Set (Ω ⊕ Ω') := { x | ((BhFormula.at i (.bmod φ χ)).imp θ).occursNom x }
      obtain ⟨g', hg'_eq, hg'_inj⟩ := exists_injOn_union_of_finite
        ((BhFormula.at i (.bmod φ χ)).imp θ).finite_occursNom
        ((Set.finite_singleton k).insert j) hg
      have his₁ : i ∈ s₁ := by simp [s₁, Set.mem_ofPred_eq, BhFormula.imp_def]
      have hφs₁ : ∀ x, φ.occursNom x → x ∈ s₁ := fun x hx ↦ by
        simp [s₁, Set.mem_ofPred_eq, BhFormula.imp_def, hx]
      have hχs₁ : ∀ x, χ.occursNom x → x ∈ s₁ := fun x hx ↦ by
        simp [s₁, Set.mem_ofPred_eq, BhFormula.imp_def, hx]
      have hθs₁ : ∀ x, θ.occursNom x → x ∈ s₁ := fun x hx ↦ by
        simp [s₁, Set.mem_ofPred_eq, BhFormula.imp_def, hx]
      have hjm : j ∈ s₁ ∪ {j, k} := Or.inr (Set.mem_insert j {k})
      have hkm : k ∈ s₁ ∪ {j, k} := Or.inr (Set.mem_insert_of_mem j (Set.mem_singleton k))
      have hprem_inj : Set.InjOn g'
          { x | (((BhFormula.at i (.bmod (.nom j) (.nom k))).and
              ((BhFormula.at j φ).and (BhFormula.at k χ))).imp θ).occursNom x } :=
        hg'_inj.mono fun x hx ↦ by
          simp only [Set.mem_ofPred_eq, BhFormula.imp_def, BhFormula.occursNom_neg,
            BhFormula.occursNom_and, BhFormula.occursNom_at, BhFormula.occursNom_bmod,
            BhFormula.occursNom_nom] at hx
          rcases hx with (((rfl | rfl | rfl) | (rfl | hxφ) | (rfl | hxχ)) | hxθ)
          · exact Or.inl his₁
          · exact hjm
          · exact hkm
          · exact hjm
          · exact Or.inl (hφs₁ x hxφ)
          · exact hkm
          · exact Or.inl (hχs₁ x hxχ)
          · exact Or.inl (hθs₁ x hxθ)
      have hgi : g' i = g i := hg'_eq i his₁
      have hφ_eq : φ.mapNom g' = φ.mapNom g :=
        BhFormula.mapNom_congr fun x hx ↦ hg'_eq x (hφs₁ x hx)
      have hχ_eq : χ.mapNom g' = χ.mapNom g :=
        BhFormula.mapNom_congr fun x hx ↦ hg'_eq x (hχs₁ x hx)
      have hθ_eq : θ.mapNom g' = θ.mapNom g :=
        BhFormula.mapNom_congr fun x hx ↦ hg'_eq x (hθs₁ x hx)
      have hnot_occ : ∀ {ξ : BhFormula P (Ω ⊕ Ω')} {m : Ω ⊕ Ω'},
          (∀ x, ξ.occursNom x → x ∈ s₁) → m ∈ s₁ ∪ {j, k} → ¬ ξ.occursNom m →
          ¬ (ξ.mapNom g).occursNom (g' m) := fun hξ hm hnm ↦ by
        rw [BhFormula.occursNom_mapNom_iff]; rintro ⟨x, hx, hgm⟩
        exact hnm (hg'_inj hm (Or.inl (hξ x hx)) (hgm.trans (hg'_eq x (hξ x hx)).symm) ▸ hx)
      have hd' : BhDerives Ax ((((BhFormula.at (g i) (.bmod (.nom (g' j)) (.nom (g' k)))).and
          ((BhFormula.at (g' j) (φ.mapNom g)).and
            (BhFormula.at (g' k) (χ.mapNom g)))).imp (θ.mapNom g))) := by
        simpa [hgi, hφ_eq, hχ_eq, hθ_eq] using ih hprem_inj
      simpa using BhDerives.paste (g i) (g' j) (g' k)
        (fun h ↦ hij (hg'_inj (Or.inl his₁) hjm (hgi.trans h)))
        (fun h ↦ hik (hg'_inj (Or.inl his₁) hkm (hgi.trans h)))
        (fun h ↦ hjk (hg'_inj hjm hkm h))
        (hnot_occ hφs₁ hjm hjφ) (hnot_occ hφs₁ hkm hkφ)
        (hnot_occ hχs₁ hjm hjχ) (hnot_occ hχs₁ hkm hkχ)
        (hnot_occ hθs₁ hjm hjθ) (hnot_occ hθs₁ hkm hkθ) hd'

private theorem exists_list_preimage_image {α β : Type*} {f : α → β} {s : Set α}
    (l : List β) (hl : ∀ b ∈ l, b ∈ f '' s) :
    ∃ l₀ : List α, (∀ a ∈ l₀, a ∈ s) ∧ l = l₀.map f := by
  induction l with
  | nil => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | cons b tl ih =>
      obtain ⟨a, ha, rfl⟩ := hl b List.mem_cons_self
      obtain ⟨l₀, hl₀, rfl⟩ := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
      exact ⟨a :: l₀, fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ ha) (hl₀ x), rfl⟩

/-- Expanding the nominal sort `Ω ↪ Ω ⊕ Ω'` preserves `Ax`-consistency when `[Infinite Ω]` and
`Ax` is nominal-free. -/
theorem Consistent.mapNom_inl [Infinite Ω] {Ax Φ : Set (BhFormula P Ω)}
    (hAx : ∀ χ ∈ Ax, ∀ i : Ω, ¬ χ.occursNom i) (hΦ : Consistent Ax Φ) :
    Consistent (BhFormula.mapNom (Sum.inl : Ω → Ω ⊕ Ω') '' Ax)
      (BhFormula.mapNom (Sum.inl : Ω → Ω ⊕ Ω') '' Φ) := by
  classical
  rw [consistent_iff, setDerives_iff]; rintro ⟨l, hl, hd⟩
  obtain ⟨l₀, hl₀, rfl⟩ := exists_list_preimage_image l hl
  let g : Ω ⊕ Ω' → Ω := fun | Sum.inl i => i | Sum.inr _ => Classical.arbitrary Ω
  have hpsi_inl : ∀ x : Ω ⊕ Ω',
      ((BhFormula.conjList (l₀.map (BhFormula.mapNom (Sum.inl : Ω → Ω ⊕ Ω')))).imp
        BhFormula.bot).occursNom x → ∃ i : Ω, x = Sum.inl i := fun x hx ↦ by
    simp only [BhFormula.imp_def, BhFormula.bot_def, BhFormula.occursNom_neg,
      BhFormula.occursNom_and, BhFormula.not_occursNom_top, or_false] at hx
    rw [← BhFormula.mapNom_conjList, BhFormula.occursNom_mapNom_iff] at hx
    rcases hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hg : Set.InjOn g
      { x | ((BhFormula.conjList (l₀.map (BhFormula.mapNom (Sum.inl : Ω → Ω ⊕ Ω')))).imp
        BhFormula.bot).occursNom x } := fun x hx y hy hxy ↦ by
    obtain ⟨ix, rfl⟩ := hpsi_inl x hx; obtain ⟨iy, rfl⟩ := hpsi_inl y hy
    exact congrArg Sum.inl hxy
  have hd₀ := BhDerives.mapNom_of_mapNom_inl hAx hd hg
  rw [BhFormula.mapNom_imp, BhFormula.mapNom_bot, ← BhFormula.mapNom_conjList,
    BhFormula.mapNom_mapNom, show g ∘ (Sum.inl : Ω → Ω ⊕ Ω') = id from funext fun _ ↦ rfl,
    BhFormula.mapNom_id] at hd₀
  exact ((consistent_iff _ _).mp hΦ) ((setDerives_iff _ _ _).mpr ⟨l₀, hl₀, hd₀⟩)

theorem Consistent.mapNom_inl_bhAx [Infinite Ω] {Φ : Set (BhFormula P Ω)}
    (hΦ : Consistent BhAx Φ) :
    Consistent BhAx (BhFormula.mapNom (Sum.inl : Ω → Ω ⊕ Ω') '' Φ) := by
  have hAx : ∀ χ ∈ (BhAx : Set (BhFormula P Ω)), ∀ i : Ω, ¬ χ.occursNom i := by
    intro _ h; rw [bhAx_def] at h; exact False.elim h
  simpa using hΦ.mapNom_inl (Ω' := Ω') hAx

theorem Consistent.mapNom_inl_bhpAx [Infinite Ω] {p₀ q₀ : P} {Φ : Set (BhFormula P Ω)}
    (hΦ : Consistent (BhpAx p₀ q₀) Φ) :
    Consistent (BhpAx p₀ q₀) (BhFormula.mapNom (Sum.inl : Ω → Ω ⊕ Ω') '' Φ) := by
  have hAx : ∀ χ ∈ (BhpAx p₀ q₀ : Set (BhFormula P Ω)), ∀ i : Ω, ¬ χ.occursNom i := by
    intro χ hχ i; rw [bhpAx_def, Set.mem_singleton_iff] at hχ
    subst hχ; exact BhFormula.not_occursNom_axD p₀ q₀ i
  simpa using hΦ.mapNom_inl (Ω' := Ω') hAx

end NominalExpansion

/-! ### Countability of `BhFormula` and Extended Lindenbaum Lemma -/

section ExtendedLindenbaum

variable {P : Type u} {Ω : Type v} {Ω' : Type v'}

/-- A set of formulas is named if it contains at least one nominal (`main.tex:963-965`). -/
def IsNamedMCS (Γ : Set (BhFormula P Ω)) : Prop := ∃ i : Ω, BhFormula.nom i ∈ Γ

theorem isNamedMCS_def (Γ : Set (BhFormula P Ω)) :
    IsNamedMCS Γ = ∃ i : Ω, BhFormula.nom i ∈ Γ := by rfl

@[simp, grind =] theorem isNamedMCS_iff (Γ : Set (BhFormula P Ω)) :
    IsNamedMCS Γ ↔ ∃ i : Ω, BhFormula.nom i ∈ Γ := by rfl

/-- A set of formulas is pasted if every `@_i B(φ, ψ) ∈ Γ` is witnessed by nominals `j, k` with
`@_i B(j, k) ∈ Γ`, `@_j φ ∈ Γ`, and `@_k ψ ∈ Γ` (`main.tex:986-988`). -/
def IsPastedMCS (Γ : Set (BhFormula P Ω)) : Prop :=
  ∀ i : Ω, ∀ φ ψ : BhFormula P Ω, BhFormula.at i (.bmod φ ψ) ∈ Γ →
    ∃ j k : Ω, BhFormula.at i (.bmod (.nom j) (.nom k)) ∈ Γ ∧
      BhFormula.at j φ ∈ Γ ∧ BhFormula.at k ψ ∈ Γ

theorem isPastedMCS_def (Γ : Set (BhFormula P Ω)) :
    IsPastedMCS Γ = ∀ i : Ω, ∀ φ ψ : BhFormula P Ω, BhFormula.at i (.bmod φ ψ) ∈ Γ →
      ∃ j k : Ω, BhFormula.at i (.bmod (.nom j) (.nom k)) ∈ Γ ∧
        BhFormula.at j φ ∈ Γ ∧ BhFormula.at k ψ ∈ Γ := by rfl

@[simp, grind =] theorem isPastedMCS_iff (Γ : Set (BhFormula P Ω)) :
    IsPastedMCS Γ ↔ ∀ i : Ω, ∀ φ ψ : BhFormula P Ω, BhFormula.at i (.bmod φ ψ) ∈ Γ →
      ∃ j k : Ω, BhFormula.at i (.bmod (.nom j) (.nom k)) ∈ Γ ∧
        BhFormula.at j φ ∈ Γ ∧ BhFormula.at k ψ ∈ Γ := by rfl

private def encodeBh (fP : P → ℕ) (fΩ : Ω → ℕ) : BhFormula P Ω → ℕ
  | .top => Nat.pair 0 0
  | .var p => Nat.pair 1 (fP p)
  | .nom i => Nat.pair 2 (fΩ i)
  | .neg φ => Nat.pair 3 (encodeBh fP fΩ φ)
  | .and φ ψ => Nat.pair 4 (Nat.pair (encodeBh fP fΩ φ) (encodeBh fP fΩ ψ))
  | .bmod φ ψ => Nat.pair 5 (Nat.pair (encodeBh fP fΩ φ) (encodeBh fP fΩ ψ))
  | .at i φ => Nat.pair 6 (Nat.pair (fΩ i) (encodeBh fP fΩ φ))

private theorem encodeBh_injective {fP : P → ℕ} {fΩ : Ω → ℕ}
    (hfP : Function.Injective fP) (hfΩ : Function.Injective fΩ) :
    Function.Injective (encodeBh fP fΩ) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | top =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      rfl
  | var p =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      exact congrArg BhFormula.var (hfP (congrArg Prod.snd hu))
  | nom i =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      exact congrArg BhFormula.nom (hfΩ (congrArg Prod.snd hu))
  | neg φ ih =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      exact congrArg BhFormula.neg (ih (congrArg Prod.snd hu))
  | and φ₁ φ₂ ih₁ ih₂ =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      have hp := Nat.pair_eq_pair.mp (congrArg Prod.snd hu)
      exact congrArg₂ BhFormula.and (ih₁ hp.1) (ih₂ hp.2)
  | bmod φ₁ φ₂ ih₁ ih₂ =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      have hp := Nat.pair_eq_pair.mp (congrArg Prod.snd hu)
      exact congrArg₂ BhFormula.bmod (ih₁ hp.1) (ih₂ hp.2)
  | «at» i φ ih =>
      have hu := congrArg Nat.unpair h; cases ψ <;> simp only [encodeBh, Nat.unpair_pair] at hu
        <;> try exact False.elim (by have := congrArg Prod.fst hu; omega)
      have hp := Nat.pair_eq_pair.mp (congrArg Prod.snd hu)
      exact congrArg₂ BhFormula.at (hfΩ hp.1) (ih hp.2)

instance instCountableBhFormula [Countable P] [Countable Ω] : Countable (BhFormula P Ω) := by
  obtain ⟨fP, hfP⟩ := exists_injective_nat P
  obtain ⟨fΩ, hfΩ⟩ := exists_injective_nat Ω
  exact (encodeBh_injective hfP hfΩ).countable

private theorem not_occursNom_conjList {i : Ω} {l : List (BhFormula P Ω)}
    (hl : ∀ χ ∈ l, ¬ χ.occursNom i) : ¬ (BhFormula.conjList l).occursNom i := by
  induction l with
  | nil => simp
  | cons χ tl ih =>
      simp only [BhFormula.conjList_cons, BhFormula.occursNom_and, not_or]
      exact ⟨hl χ List.mem_cons_self, ih fun ξ hξ ↦ hl ξ (List.mem_cons_of_mem _ hξ)⟩

private theorem consistent_insert_fresh_nom {Ax Δ : Set (BhFormula P Ω)} (hcon : Consistent Ax Δ)
    {k : Ω} (hk : ∀ χ ∈ Δ, ¬ χ.occursNom k) : Consistent Ax (insert (BhFormula.nom k) Δ) := by
  rw [consistent_iff, setDerives_insert_iff, setDerives_iff]
  rintro ⟨l, hl, hd⟩
  have hswap : BhDerives Ax ((BhFormula.nom k).imp ((BhFormula.conjList l).imp BhFormula.bot)) :=
    BhDerives.taut_mp hd ((BhFormula.isPropositionalTautology_iff _).mpr fun v ↦ by
      simp only [BhFormula.propEval_imp, BhFormula.propEval_bot]; exact fun f hk' hl' ↦ f hl' hk')
  have hnot : ¬ ((BhFormula.conjList l).imp BhFormula.bot).occursNom k := by
    simp only [BhFormula.imp_def, BhFormula.bot_def, BhFormula.occursNom_neg,
      BhFormula.occursNom_and, BhFormula.not_occursNom_top, or_false]
    exact not_occursNom_conjList fun χ hχ ↦ hk χ (hl χ hχ)
  exact ((consistent_iff _ _).mp hcon)
    ((setDerives_iff _ _ _).mpr ⟨l, hl, BhDerives.name k hnot hswap⟩)

private def pasteWitness (i j k : Ω) (φ ψ : BhFormula P Ω) : BhFormula P Ω :=
  (BhFormula.at i (.bmod (.nom j) (.nom k))).and ((BhFormula.at j φ).and (BhFormula.at k ψ))

private theorem consistent_insert_paste_witness {Ax Δ : Set (BhFormula P Ω)}
    {i j k : Ω} {φ ψ : BhFormula P Ω}
    (hcon : Consistent Ax (insert (BhFormula.at i (.bmod φ ψ)) Δ))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hjφ : ¬ φ.occursNom j) (hkφ : ¬ φ.occursNom k)
    (hjψ : ¬ ψ.occursNom j) (hkψ : ¬ ψ.occursNom k)
    (hjΔ : ∀ χ ∈ Δ, ¬ χ.occursNom j) (hkΔ : ∀ χ ∈ Δ, ¬ χ.occursNom k) :
    Consistent Ax (insert (pasteWitness i j k φ ψ)
      (insert (BhFormula.at i (.bmod φ ψ)) Δ)) := by
  rw [consistent_iff, setDerives_insert_iff, setDerives_insert_iff, setDerives_iff]
  rintro ⟨l, hl, hd⟩
  let θ := ((BhFormula.conjList l).and (BhFormula.at i (.bmod φ ψ))).imp BhFormula.bot
  have hWp : BhDerives Ax ((pasteWitness i j k φ ψ).imp θ) :=
    BhDerives.taut_mp hd ((BhFormula.isPropositionalTautology_iff _).mpr fun v ↦ by
      simp only [θ, BhFormula.propEval_imp, BhFormula.propEval_and, BhFormula.propEval_bot]; tauto)
  have hjθ : ¬ θ.occursNom j := by
    simp only [θ, BhFormula.imp_def, BhFormula.bot_def, BhFormula.occursNom_neg,
      BhFormula.occursNom_and, BhFormula.occursNom_at, BhFormula.occursNom_bmod,
      BhFormula.not_occursNom_top, or_false, not_or]
    exact ⟨not_occursNom_conjList (fun χ hχ ↦ hjΔ χ (hl χ hχ)), hij.symm, hjφ, hjψ⟩
  have hkθ : ¬ θ.occursNom k := by
    simp only [θ, BhFormula.imp_def, BhFormula.bot_def, BhFormula.occursNom_neg,
      BhFormula.occursNom_and, BhFormula.occursNom_at, BhFormula.occursNom_bmod,
      BhFormula.not_occursNom_top, or_false, not_or]
    exact ⟨not_occursNom_conjList (fun χ hχ ↦ hkΔ χ (hl χ hχ)), hik.symm, hkφ, hkψ⟩
  have hpasted := BhDerives.paste i j k hij hik hjk hjφ hkφ hjψ hkψ hjθ hkθ hWp
  have hback : BhDerives Ax
      ((BhFormula.conjList l).imp ((BhFormula.at i (.bmod φ ψ)).imp BhFormula.bot)) :=
    BhDerives.taut_mp hpasted ((BhFormula.isPropositionalTautology_iff _).mpr fun v ↦ by
      simp only [θ, BhFormula.propEval_imp, BhFormula.propEval_and, BhFormula.propEval_bot]; tauto)
  exact ((consistent_iff _ _).mp hcon)
    (setDerives_insert_iff.mpr ((setDerives_iff _ _ _).mpr ⟨l, hl, hback⟩))

private def usedRightNoms : List (BhFormula P (Ω ⊕ Ω')) → Set Ω'
  | [] => ∅
  | χ :: tl => (Sum.inr ⁻¹' { x | χ.occursNom x }) ∪ usedRightNoms tl

private theorem finite_usedRightNoms (S : List (BhFormula P (Ω ⊕ Ω'))) :
    (usedRightNoms S).Finite := by
  induction S with
  | nil => exact Set.finite_empty
  | cons χ tl ih => exact (χ.finite_occursNom.preimage Sum.inr_injective.injOn).union ih

private theorem not_occursNom_inr_of_notMem_usedRightNoms {S : List (BhFormula P (Ω ⊕ Ω'))}
    {m : Ω'} (hm : m ∉ usedRightNoms S) {χ : BhFormula P (Ω ⊕ Ω')} (hχ : χ ∈ S) :
    ¬ χ.occursNom (Sum.inr m) := by
  induction S with
  | nil => exact False.elim (List.not_mem_nil hχ)
  | cons ξ tl ih =>
      simp only [usedRightNoms, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or] at hm
      exact (List.mem_cons.mp hχ).elim (fun e ↦ e ▸ hm.1) (ih hm.2)

private noncomputable def pickFreshPair [Infinite Ω'] (S : List (BhFormula P (Ω ⊕ Ω'))) :
    Ω' × Ω' :=
  let hbad := finite_usedRightNoms S
  let j' := (Set.infinite_univ.sdiff hbad).nonempty.choose
  let k' := (Set.infinite_univ.sdiff (hbad.insert j')).nonempty.choose
  (j', k')

private theorem pickFreshPair_spec [Infinite Ω'] (S : List (BhFormula P (Ω ⊕ Ω'))) :
    (pickFreshPair S).1 ∉ usedRightNoms S ∧
      (pickFreshPair S).2 ∉ usedRightNoms S ∧
      (pickFreshPair S).1 ≠ (pickFreshPair S).2 := by
  let hbad := finite_usedRightNoms S
  have hj := (Set.infinite_univ.sdiff hbad).nonempty.choose_spec
  let j' := (Set.infinite_univ.sdiff hbad).nonempty.choose
  have hk := (Set.infinite_univ.sdiff (hbad.insert j')).nonempty.choose_spec
  exact ⟨hj.2, fun hb ↦ hk.2 (Set.mem_insert_of_mem j' hb),
    fun e ↦ hk.2 (Set.mem_insert_iff.mpr (Or.inl e.symm))⟩

private noncomputable def lindenbaumAdd [Infinite Ω'] (θ : BhFormula P (Ω ⊕ Ω'))
    (S : List (BhFormula P (Ω ⊕ Ω'))) : List (BhFormula P (Ω ⊕ Ω')) :=
  match θ with
  | BhFormula.at i (.bmod φ ψ) =>
      let jk := pickFreshPair (BhFormula.at i (.bmod φ ψ) :: S)
      pasteWitness i (Sum.inr jk.1) (Sum.inr jk.2) φ ψ :: BhFormula.at i (.bmod φ ψ) :: S
  | θ => θ :: S

private theorem mem_lindenbaumAdd_self [Infinite Ω'] (θ : BhFormula P (Ω ⊕ Ω'))
    (S : List (BhFormula P (Ω ⊕ Ω'))) : θ ∈ lindenbaumAdd θ S := by
  cases θ with
  | «at» i sub => cases sub <;> simp [lindenbaumAdd]
  | _ => simp [lindenbaumAdd]

private theorem subset_lindenbaumAdd [Infinite Ω'] (θ : BhFormula P (Ω ⊕ Ω'))
    (S : List (BhFormula P (Ω ⊕ Ω'))) : ∀ x ∈ S, x ∈ lindenbaumAdd θ S := by
  intro x hx
  cases θ with
  | «at» i sub => cases sub <;> simp [lindenbaumAdd, hx]
  | _ => simp [lindenbaumAdd, hx]

/-- Extended Lindenbaum Lemma (`main.tex:992-1005`): every `Ax`-consistent set `Φ` in a countable
language `(P, Ω)` with `[Infinite Ω]` and nominal-free `Ax` extends in `Ω ⊕ Ω'` (for any
countably infinite `Ω'`) to a named and pasted maximally consistent set. -/
theorem exists_named_pasted_mcs (Ω' : Type v')
    [Countable P] [Countable Ω] [Infinite Ω] [Countable Ω'] [Infinite Ω']
    {Ax : Set (BhFormula P Ω)} (hAx : ∀ χ ∈ Ax, ∀ i : Ω, ¬ χ.occursNom i)
    {Φ : Set (BhFormula P Ω)} (hΦ : Consistent Ax Φ) :
    ∃ Γ : Set (BhFormula P (Ω ⊕ Ω')),
      BhFormula.mapNom Sum.inl '' Φ ⊆ Γ ∧
      IsMaxConsistent (BhFormula.mapNom Sum.inl '' Ax) Γ ∧
      IsNamedMCS Γ ∧ IsPastedMCS Γ := by
  classical
  let Ax' : Set (BhFormula P (Ω ⊕ Ω')) := BhFormula.mapNom Sum.inl '' Ax
  let Φ' : Set (BhFormula P (Ω ⊕ Ω')) := BhFormula.mapNom Sum.inl '' Φ
  have hΦ' : Consistent Ax' Φ' := hΦ.mapNom_inl hAx
  have hΦ'_inr : ∀ χ ∈ Φ', ∀ m : Ω', ¬ χ.occursNom (Sum.inr m) := by
    rintro _ ⟨_, _, rfl⟩ m; rw [BhFormula.occursNom_mapNom_iff]; rintro ⟨_, _, ⟨⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (BhFormula P (Ω ⊕ Ω'))
  let k₀ : Ω' := Classical.arbitrary Ω'
  let stageSet (S : List (BhFormula P (Ω ⊕ Ω'))) : Set (BhFormula P (Ω ⊕ Ω')) := Φ' ∪ { x | x ∈ S }
  have stageSet_cons (φ : BhFormula P (Ω ⊕ Ω')) (S : List (BhFormula P (Ω ⊕ Ω'))) :
      stageSet (φ :: S) = insert φ (stageSet S) := by
    ext x; simp [stageSet, Set.mem_ofPred_eq, or_left_comm]
  let step (n : ℕ) (S : List (BhFormula P (Ω ⊕ Ω'))) : List (BhFormula P (Ω ⊕ Ω')) :=
    if Consistent Ax' (insert (enum n) (stageSet S)) then lindenbaumAdd (enum n) S else S
  let S : ℕ → List (BhFormula P (Ω ⊕ Ω')) := Nat.rec [BhFormula.nom (Sum.inr k₀)] step
  have hS_sub : ∀ n : ℕ, ∀ x ∈ S n, x ∈ S (n + 1) := by
    intro n x hx; change x ∈ step n (S n); dsimp only [step]
    split_ifs with hcon
    · exact subset_lindenbaumAdd (enum n) (S n) x hx
    · exact hx
  have hStage_mono : ∀ {m n : ℕ}, m ≤ n → stageSet (S m) ⊆ stageSet (S n) := by
    intro m n hmn; induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih =>
        exact ih.trans fun x hx ↦ hx.elim Or.inl (fun hxS ↦ Or.inr (hS_sub k x hxS))
  have hStage_con : ∀ n : ℕ, Consistent Ax' (stageSet (S n)) := by
    intro n; induction n with
    | zero =>
        change Consistent Ax' (stageSet [BhFormula.nom (Sum.inr k₀)])
        rw [stageSet_cons, show stageSet [] = Φ' by ext x; simp [stageSet]]
        exact consistent_insert_fresh_nom hΦ' fun χ hχ ↦ hΦ'_inr χ hχ k₀
    | succ n ih =>
        change Consistent Ax' (stageSet (step n (S n))); dsimp only [step]
        split_ifs with hcon
        · generalize enum n = θ at hcon ⊢
          cases θ with
          | «at» i sub =>
              cases sub with
              | bmod φ ψ =>
                  simp only [lindenbaumAdd, stageSet_cons]
                  obtain ⟨hj'bad, hk'bad, hjk'⟩ :=
                    pickFreshPair_spec (BhFormula.at i (.bmod φ ψ) :: S n)
                  have hj_at := not_occursNom_inr_of_notMem_usedRightNoms hj'bad List.mem_cons_self
                  have hk_at := not_occursNom_inr_of_notMem_usedRightNoms hk'bad List.mem_cons_self
                  simp only [BhFormula.occursNom_at, BhFormula.occursNom_bmod, not_or]
                    at hj_at hk_at
                  have hst {m : Ω'} (hm : m ∉ usedRightNoms (BhFormula.at i (.bmod φ ψ) :: S n)) :
                      ∀ χ ∈ stageSet (S n), ¬ χ.occursNom (Sum.inr m) := fun χ hχ ↦
                    hχ.elim (fun hΦ ↦ hΦ'_inr χ hΦ m) fun hS ↦
                      not_occursNom_inr_of_notMem_usedRightNoms hm (List.mem_cons_of_mem _ hS)
                  exact consistent_insert_paste_witness hcon (Ne.symm hj_at.1) (Ne.symm hk_at.1)
                    (fun h ↦ hjk' (Sum.inr_injective h)) hj_at.2.1 hk_at.2.1 hj_at.2.2 hk_at.2.2
                    (hst hj'bad) (hst hk'bad)
              | top | var | nom | neg | and | «at» =>
                  simpa only [lindenbaumAdd, stageSet_cons] using hcon
          | top | var | nom | neg | and | bmod =>
              simpa only [lindenbaumAdd, stageSet_cons] using hcon
        · exact ih
  let Γ : Set (BhFormula P (Ω ⊕ Ω')) := ⋃ n : ℕ, stageSet (S n)
  have hΓ_con : Consistent Ax' Γ := by
    rw [consistent_iff, setDerives_iff]; rintro ⟨l, hl, hd⟩
    have hexN : ∀ l' : List (BhFormula P (Ω ⊕ Ω')), (∀ χ ∈ l', χ ∈ Γ) →
        ∃ N : ℕ, ∀ χ ∈ l', χ ∈ stageSet (S N) := by
      intro l' hl'; induction l' with
      | nil => exact ⟨0, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      | cons χ tl ih =>
          obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hl' χ List.mem_cons_self)
          obtain ⟨n₂, hn₂⟩ := ih fun ξ hξ ↦ hl' ξ (List.mem_cons_of_mem _ hξ)
          refine ⟨max n₁ n₂, fun ξ hξ ↦ ?_⟩
          rcases List.mem_cons.mp hξ with rfl | htl
          · exact hStage_mono (Nat.le_max_left n₁ n₂) hn₁
          · exact hStage_mono (Nat.le_max_right n₁ n₂) (hn₂ ξ htl)
    obtain ⟨N, hN⟩ := hexN l hl
    exact ((consistent_iff _ _).mp (hStage_con N)) ((setDerives_iff _ _ _).mpr ⟨l, hN, hd⟩)
  have hmem_of_con : ∀ (n : ℕ), Consistent Ax' (insert (enum n) (stageSet (S n))) →
      enum n ∈ S (n + 1) := by
    intro n hcon; change enum n ∈ step n (S n); dsimp only [step]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcon h]
    exact mem_lindenbaumAdd_self (enum n) (S n)
  have hΓ_mcs : IsMaxConsistent Ax' Γ := by
    rw [isMaxConsistent_iff]
    refine ⟨hΓ_con, fun Δ hΔ hsub ↦ Set.Subset.antisymm (fun θ hθ ↦ ?_) hsub⟩
    obtain ⟨n, rfl⟩ := henum θ
    have hsub_n : insert (enum n) (stageSet (S n)) ⊆ Δ := fun x hx ↦
      (Set.mem_insert_iff.mp hx).elim (fun e ↦ e ▸ hθ)
        (fun hxS ↦ hsub (Set.mem_iUnion.mpr ⟨n, hxS⟩))
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (hmem_of_con n (hΔ.mono hsub_n))⟩
  have hΓ_named : IsNamedMCS Γ :=
    ⟨Sum.inr k₀, Set.mem_iUnion.mpr ⟨0, Or.inr List.mem_cons_self⟩⟩
  have hΓ_pasted : IsPastedMCS Γ := by
    intro i φ ψ hat
    obtain ⟨n, hn⟩ := henum (BhFormula.at i (.bmod φ ψ))
    have hcon_n : Consistent Ax' (insert (enum n) (stageSet (S n))) := by
      refine hΓ_con.mono fun x hx ↦ ?_
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · rwa [hn]
      · exact Set.mem_iUnion.mpr ⟨n, hxS⟩
    have hstep : S (n + 1) = lindenbaumAdd (BhFormula.at i (.bmod φ ψ)) (S n) := by
      change step n (S n) = _; dsimp only [step]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcon_n h, hn]
    let jk := pickFreshPair (BhFormula.at i (.bmod φ ψ) :: S n)
    have hWp_mem : pasteWitness i (Sum.inr jk.1) (Sum.inr jk.2) φ ψ ∈ Γ := by
      refine Set.mem_iUnion.mpr ⟨n + 1, Or.inr ?_⟩; rw [hstep]; exact List.mem_cons_self
    obtain ⟨h1, h23⟩ := (hΓ_mcs.and_mem_iff _ _).mp hWp_mem
    obtain ⟨h2, h3⟩ := (hΓ_mcs.and_mem_iff _ _).mp h23
    exact ⟨Sum.inr jk.1, Sum.inr jk.2, h1, h2, h3⟩
  exact ⟨Γ, fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩, hΓ_mcs, hΓ_named, hΓ_pasted⟩

theorem exists_named_pasted_mcs_bhAx (Ω' : Type v')
    [Countable P] [Countable Ω] [Infinite Ω] [Countable Ω'] [Infinite Ω']
    {Φ : Set (BhFormula P Ω)} (hΦ : Consistent BhAx Φ) :
    ∃ Γ : Set (BhFormula P (Ω ⊕ Ω')),
      BhFormula.mapNom Sum.inl '' Φ ⊆ Γ ∧ IsMaxConsistent BhAx Γ ∧
      IsNamedMCS Γ ∧ IsPastedMCS Γ := by
  have hAx : ∀ χ ∈ (BhAx : Set (BhFormula P Ω)), ∀ i : Ω, ¬ χ.occursNom i := by
    intro _ h; rw [bhAx_def] at h; exact False.elim h
  simpa using exists_named_pasted_mcs Ω' hAx hΦ

theorem exists_named_pasted_mcs_bhpAx (Ω' : Type v')
    [Countable P] [Countable Ω] [Infinite Ω] [Countable Ω'] [Infinite Ω']
    {p₀ q₀ : P} {Φ : Set (BhFormula P Ω)} (hΦ : Consistent (BhpAx p₀ q₀) Φ) :
    ∃ Γ : Set (BhFormula P (Ω ⊕ Ω')),
      BhFormula.mapNom Sum.inl '' Φ ⊆ Γ ∧ IsMaxConsistent (BhpAx p₀ q₀) Γ ∧
      IsNamedMCS Γ ∧ IsPastedMCS Γ := by
  have hAx : ∀ χ ∈ (BhpAx p₀ q₀ : Set (BhFormula P Ω)), ∀ i : Ω, ¬ χ.occursNom i := by
    intro χ hχ i; rw [bhpAx_def, Set.mem_singleton_iff] at hχ
    subst hχ; exact BhFormula.not_occursNom_axD p₀ q₀ i
  simpa using exists_named_pasted_mcs Ω' hAx hΦ

end ExtendedLindenbaum

/-! ### Canonical named model, Existence Lemma, Truth Lemma, and completeness of `Bh` -/

section CanonicalModelAndCompleteness

variable {P : Type u} {Ω : Type v}

/-- Worlds of the canonical model yielded by `Γ`: named sets `Δ_i = yieldedSet Γ i`
(`main.tex:1009-1013`). -/
abbrev CanonicalWorld (Γ : Set (BhFormula P Ω)) : Type (max u v) :=
  { u : Set (BhFormula P Ω) // ∃ i : Ω, u = yieldedSet Γ i }

/-- Canonical nominal valuation mapping `i : Ω` to `yieldedSet Γ i`. -/
def canonicalNomVal (Γ : Set (BhFormula P Ω)) (i : Ω) : CanonicalWorld Γ :=
  ⟨yieldedSet Γ i, i, rfl⟩

@[simp] theorem canonicalNomVal_coe (Γ : Set (BhFormula P Ω)) (i : Ω) :
    (canonicalNomVal Γ i).1 = yieldedSet Γ i := by rfl

theorem canonicalNomVal_surjective (Γ : Set (BhFormula P Ω)) :
    Function.Surjective (canonicalNomVal Γ) := by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩

theorem canonicalNomVal_isNamedModel (Γ : Set (BhFormula P Ω)) : IsNamedModel (canonicalNomVal Γ) :=
  (isNamedModel_iff _).mpr (canonicalNomVal_surjective Γ)

instance instNonemptyCanonicalWorld [Nonempty Ω] (Γ : Set (BhFormula P Ω)) :
    Nonempty (CanonicalWorld Γ) :=
  let ⟨i⟩ := ‹Nonempty Ω›; ⟨canonicalNomVal Γ i⟩

instance instCountableCanonicalWorld [Countable Ω] (Γ : Set (BhFormula P Ω)) :
    Countable (CanonicalWorld Γ) :=
  (canonicalNomVal_surjective Γ).countable

/-- Canonical propositional valuation `{ u | .var p ∈ u.1 }` (`main.tex:1015`). -/
def canonicalPropVal (Γ : Set (BhFormula P Ω)) (p : P) : Set (CanonicalWorld Γ) :=
  { u | BhFormula.var p ∈ u.1 }

theorem canonicalPropVal_def (Γ : Set (BhFormula P Ω)) (p : P) :
    canonicalPropVal Γ p = { u | BhFormula.var p ∈ u.1 } := by rfl

@[simp, grind =] theorem mem_canonicalPropVal_iff {Γ : Set (BhFormula P Ω)} {p : P}
    {u : CanonicalWorld Γ} : u ∈ canonicalPropVal Γ p ↔ BhFormula.var p ∈ u.1 := by rfl

/-- Canonical ternary betweenness relation `B^Γ(u, v, w)` (`main.tex:1014`). -/
def canonicalBetweenness (Γ : Set (BhFormula P Ω)) (u v w : CanonicalWorld Γ) : Prop :=
  ∀ φ ψ : BhFormula P Ω, φ ∈ u.1 → ψ ∈ w.1 → BhFormula.bmod φ ψ ∈ v.1

theorem canonicalBetweenness_def (Γ : Set (BhFormula P Ω)) (u v w : CanonicalWorld Γ) :
    canonicalBetweenness Γ u v w =
      ∀ φ ψ : BhFormula P Ω, φ ∈ u.1 → ψ ∈ w.1 → BhFormula.bmod φ ψ ∈ v.1 := by rfl

@[simp] theorem canonicalBetweenness_iff {Γ : Set (BhFormula P Ω)} {u v w : CanonicalWorld Γ} :
    canonicalBetweenness Γ u v w ↔
      ∀ φ ψ : BhFormula P Ω, φ ∈ u.1 → ψ ∈ w.1 → BhFormula.bmod φ ψ ∈ v.1 := by rfl

theorem isMaxConsistent_canonicalWorld {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (u : CanonicalWorld Γ) : IsMaxConsistent Ax u.1 := by
  rcases u with ⟨_, i, rfl⟩; exact yieldedSet_isMaxConsistent hΓ i

/-- In the canonical model yielded by an `Ax`-MCS `Γ`, `{ u ∈ W^Γ | i ∈ u } = { Δ_i }`
(`main.tex:1015-1019`). -/
theorem canonicalNomVal_eq_iff_nom_mem {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (u : CanonicalWorld Γ) (i : Ω) : u = canonicalNomVal Γ i ↔ BhFormula.nom i ∈ u.1 := by
  rcases u with ⟨_, j, rfl⟩
  simp only [Subtype.ext_iff, canonicalNomVal_coe]
  exact ⟨fun h ↦ h ▸ nom_mem_yieldedSet hΓ i, fun h ↦ (yieldedSet_eq_of_nom_mem hΓ h).symm⟩

theorem exists_canonicalWorld_eq_of_isNamedMCS {Ax Γ : Set (BhFormula P Ω)}
    (hΓ : IsMaxConsistent Ax Γ) (hnamed : IsNamedMCS Γ) : ∃ u : CanonicalWorld Γ, u.1 = Γ := by
  obtain ⟨k, hk⟩ := hnamed
  exact ⟨canonicalNomVal Γ k, (eq_yieldedSet_of_nom_mem hΓ hk).symm⟩

/-- Existence Lemma (`lem:existence`, `main.tex:1028-1035`): if `B(φ, ψ) ∈ u` in the canonical
model of a pasted maximally consistent set `Γ`, then there exist `v, w ∈ W^Γ` with
`B^Γ(v, u, w)`, `φ ∈ v`, and `ψ ∈ w`. -/
theorem canonical_existence {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (hpaste : IsPastedMCS Γ) {u : CanonicalWorld Γ} {φ ψ : BhFormula P Ω}
    (h : BhFormula.bmod φ ψ ∈ u.1) :
    ∃ v w : CanonicalWorld Γ, canonicalBetweenness Γ v u w ∧ φ ∈ v.1 ∧ ψ ∈ w.1 := by
  rcases u with ⟨_, i, rfl⟩
  obtain ⟨j, k, hbjk, hjφ, hkψ⟩ := hpaste i φ ψ (mem_yieldedSet_iff.mp h)
  refine ⟨canonicalNomVal Γ j, canonicalNomVal Γ k, ?_,
    mem_yieldedSet_iff.mpr hjφ, mem_yieldedSet_iff.mpr hkψ⟩
  rw [canonicalBetweenness_iff]; intro δ γ hδ hγ
  have hΔi : IsMaxConsistent Ax (yieldedSet Γ i) := yieldedSet_isMaxConsistent hΓ i
  have hat_δ : BhFormula.at j δ ∈ yieldedSet Γ i :=
    (at_mem_yieldedSet_iff hΓ j i δ).mpr (mem_yieldedSet_iff.mp hδ)
  have hat_γ : BhFormula.at k γ ∈ yieldedSet Γ i :=
    (at_mem_yieldedSet_iff hΓ k i γ).mpr (mem_yieldedSet_iff.mp hγ)
  have hprem : ((BhFormula.bmod (.nom j) (.nom k)).and
      ((BhFormula.at j δ).and (.at k γ))) ∈ yieldedSet Γ i :=
    (hΔi.and_mem_iff _ _).mpr ⟨mem_yieldedSet_iff.mpr hbjk,
      (hΔi.and_mem_iff _ _).mpr ⟨hat_δ, hat_γ⟩⟩
  exact hΔi.mp (hΔi.mem_of_derives (BhDerives.bridge j k δ γ)) hprem

/-- Truth Lemma (`main.tex:1037-1039`): satisfaction in the canonical named model of a pasted
maximally consistent set coincides with set membership. -/
theorem canonical_truth_iff {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (hpaste : IsPastedMCS Γ) (u : CanonicalWorld Γ) (φ : BhFormula P Ω) :
    φ.Satisfies (canonicalBetweenness Γ) (canonicalPropVal Γ) (canonicalNomVal Γ) u ↔
      φ ∈ u.1 := by
  induction φ generalizing u with
  | top =>
      simp only [BhFormula.satisfies_top, true_iff]
      exact (isMaxConsistent_canonicalWorld hΓ u).top_mem
  | var p => simp
  | nom j => rw [BhFormula.satisfies_nom, canonicalNomVal_eq_iff_nom_mem hΓ u j]
  | neg ψ ih =>
      rw [BhFormula.satisfies_neg, ih u, (isMaxConsistent_canonicalWorld hΓ u).neg_mem_iff]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      rw [BhFormula.satisfies_and, ih₁ u, ih₂ u, (isMaxConsistent_canonicalWorld hΓ u).and_mem_iff]
  | bmod ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [BhFormula.satisfies_bmod, ih₁, ih₂]
      exact ⟨fun ⟨v, w, hv, hw, hb⟩ ↦ (canonicalBetweenness_iff.mp hb) ψ₁ ψ₂ hv hw,
        fun h ↦ let ⟨v, w, hb, hv, hw⟩ := canonical_existence hΓ hpaste h; ⟨v, w, hv, hw, hb⟩⟩
  | «at» j ψ ih =>
      rcases u with ⟨_, i, rfl⟩
      rw [BhFormula.satisfies_at, ih (canonicalNomVal Γ j), canonicalNomVal_coe,
        mem_yieldedSet_iff, at_mem_yieldedSet_iff hΓ j i ψ]

/-- Every pure theorem of `BhDerives Ax` is frame-valid on `canonicalBetweenness Γ` for any
pasted `Ax`-maximally consistent set `Γ`. -/
theorem canonicalBetweenness_validOnFrame_of_derives_pure {Ax Γ : Set (BhFormula P Ω)}
    (hΓ : IsMaxConsistent Ax Γ) (hpaste : IsPastedMCS Γ)
    {φ : BhFormula P Ω} (hpure : φ.IsPure) (hd : BhDerives Ax φ) :
    φ.ValidOnFrame (canonicalBetweenness Γ) := by
  refine validOnFrame_of_namedModel (canonicalBetweenness Γ) (canonicalPropVal Γ)
    (canonicalNomVal Γ) (canonicalNomVal_isNamedModel Γ) hpure fun ψ hinst ↦ ?_
  obtain ⟨_, f, rfl⟩ := (isPureInstance_iff _ _).mp hinst
  rw [BhFormula.validInModel_iff]; intro u
  rw [canonical_truth_iff hΓ hpaste u (φ.mapNom f), BhFormula.mapNom_def]
  exact (isMaxConsistent_canonicalWorld hΓ u).mem_of_derives (BhDerives.subst .var f hd)

/-- For `[Infinite Ω]` and any pasted `Ax`-maximally consistent set `Γ`, the canonical frame
`canonicalBetweenness Γ` belongs to `DLBWE`. -/
theorem canonicalBetweenness_isDLBWE [Infinite Ω] {Ax Γ : Set (BhFormula P Ω)}
    (hΓ : IsMaxConsistent Ax Γ) (hpaste : IsPastedMCS Γ) : IsDLBWE (canonicalBetweenness Γ) :=
  isDLBWE_of_validOnFrame_axHB P Ω
    (fun i j k ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB1 i j k) (BhDerives.hb1 i j k))
    (fun i j ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB2 i j) (BhDerives.hb2 i j))
    (fun i j k ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB3 i j k) (BhDerives.hb3 i j k))
    (fun i j k l ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB4 i j k l) (BhDerives.hb4 i j k l))
    (fun i j k l ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB5 i j k l) (BhDerives.hb5 i j k l))
    (fun i j k ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB6 i j k) (BhDerives.hb6 i j k))
    (canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      BhFormula.isPure_axHB7 BhDerives.hb7)
    (fun i j ↦ canonicalBetweenness_validOnFrame_of_derives_pure hΓ hpaste
      (BhFormula.isPure_axHB8' i j) (BhDerives.hb8' i j))

/-- Completeness Theorem for `Bh` (Theorem 7.10, `th:completeness-for-Bh`, `main.tex:1041-1052`):
every `Bh`-consistent set `Φ` in a countable language with infinitely many nominals is
satisfiable in a countable named model (over `Ω ⊕ ℕ`) whose underlying frame validates
`(HB1)`--`(HB8')` and belongs to `DLBWE`. -/
theorem bh_completeness [Countable P] [Countable Ω] [Infinite Ω]
    {Φ : Set (BhFormula P Ω)} (hΦ : Consistent BhAx Φ) :
    ∃ (W : Type (max u v)) (_ : Nonempty W) (_ : Countable W)
      (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω ⊕ ℕ → W) (w₀ : W),
      IsNamedModel nomVal ∧
      (∀ i j k : Ω ⊕ ℕ, (BhFormula.axHB1 i j k : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      (∀ i j : Ω ⊕ ℕ, (BhFormula.axHB2 i j : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      (∀ i j k : Ω ⊕ ℕ, (BhFormula.axHB3 i j k : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      (∀ i j k l : Ω ⊕ ℕ, (BhFormula.axHB4 i j k l : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      (∀ i j k l : Ω ⊕ ℕ, (BhFormula.axHB5 i j k l : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      (∀ i j k : Ω ⊕ ℕ, (BhFormula.axHB6 i j k : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      (BhFormula.axHB7 : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B ∧
      (∀ i j : Ω ⊕ ℕ, (BhFormula.axHB8' i j : BhFormula P (Ω ⊕ ℕ)).ValidOnFrame B) ∧
      IsDLBWE B ∧ ∀ φ ∈ Φ, φ.Satisfies B propVal (nomVal ∘ Sum.inl) w₀ := by
  obtain ⟨Γ, hsub, hΓ, hnamed, hpaste⟩ := exists_named_pasted_mcs_bhAx ℕ hΦ
  obtain ⟨w₀, hw₀⟩ := exists_canonicalWorld_eq_of_isNamedMCS hΓ hnamed
  have hB : IsDLBWE (canonicalBetweenness Γ) := canonicalBetweenness_isDLBWE hΓ hpaste
  refine ⟨CanonicalWorld Γ, inferInstance, inferInstance, canonicalBetweenness Γ,
    canonicalPropVal Γ, canonicalNomVal Γ, w₀, canonicalNomVal_isNamedModel Γ,
    validOnFrame_axHB1_of_isB1 hB.b1, validOnFrame_axHB2_of_isB2 hB.b2,
    validOnFrame_axHB3_of_isB3 hB.b3, hB.toIsLBWE.validOnFrame_axHB4,
    hB.toIsLBWE.validOnFrame_axHB5, validOnFrame_axHB6_of_isB6 hB.b6,
    validOnFrame_axHB7_of_isB7 hB.b7, hB.validOnFrame_axHB8', hB, fun φ hφ ↦ ?_⟩
  rw [← BhFormula.satisfies_mapNom, canonical_truth_iff hΓ hpaste w₀, hw₀]
  exact hsub ⟨φ, hφ, rfl⟩

/-- Every `Bh`-consistent set of formulas in a countable language with infinitely many nominals
is satisfiable on `(ℚ, betweenOfLt)`. -/
theorem bh_satisfiable_on_rat_of_consistent [Countable P] [Countable Ω] [Infinite Ω]
    {Φ : Set (BhFormula P Ω)} (hΦ : Consistent BhAx Φ) :
    ∃ (propVal : P → Set ℚ) (nomVal : Ω → ℚ) (q₀ : ℚ),
      ∀ φ ∈ Φ, φ.Satisfies (betweenOfLt : ℚ → ℚ → ℚ → Prop) propVal nomVal q₀ := by
  obtain ⟨W, _, _, B, pV, nV, w₀, _, _, _, _, _, _, _, _, _, hB, hsat⟩ := bh_completeness hΦ
  obtain ⟨e, he⟩ := exists_equiv_rat_of_countable_isDLBWE hB
  refine ⟨fun p ↦ { q : ℚ | e.symm q ∈ pV p }, fun i ↦ e (nV (Sum.inl i)), e w₀, fun φ hφ ↦ ?_⟩
  exact (BhFormula.satisfies_equiv_iff e he pV (nV ∘ Sum.inl) w₀ φ).mp (hsat φ hφ)

private theorem consistent_singleton_neg_of_not_bhProvable {φ : BhFormula P Ω}
    (h : ¬ BhProvable φ) : Consistent BhAx {φ.neg} := by
  have heq : ({φ.neg} : Set (BhFormula P Ω)) = insert φ.neg ∅ := by ext; simp
  rw [heq, consistent_insert_iff, setDerives_iff]
  rintro ⟨l, hl, hd⟩
  have hnil : l = [] := by
    cases l with
    | nil => rfl
    | cons ψ _ => exact False.elim (hl ψ List.mem_cons_self)
  subst hnil; rw [bhProvable_def] at h
  refine h (BhDerives.taut_mp hd ((BhFormula.isPropositionalTautology_iff _).mpr fun v ↦ ?_))
  simp only [BhFormula.conjList_nil, BhFormula.propEval_imp, BhFormula.propEval_top,
    BhFormula.propEval_neg]
  tauto

/-- Corollary 7.11 (`main.tex:1054-1059`): in a countable language with infinitely many nominals,
every formula valid on `(ℚ, betweenOfLt)` is provable in `Bh` (and conversely). -/
theorem bhProvable_iff_validOnRat [Countable P] [Countable Ω] [Infinite Ω] (φ : BhFormula P Ω) :
    BhProvable φ ↔ φ.ValidOnFrame (betweenOfLt : ℚ → ℚ → ℚ → Prop) := by
  refine ⟨fun hd ↦ hd.validOnFrame_of_isDLBWE (isDLBWE_betweenOfLt (W := ℚ)), fun hval ↦ ?_⟩
  by_contra hnot
  obtain ⟨pV, nV, q₀, hsat⟩ :=
    bh_satisfiable_on_rat_of_consistent (consistent_singleton_neg_of_not_bhProvable hnot)
  exact (BhFormula.satisfies_neg φ).mp (hsat φ.neg (Set.mem_singleton _))
    ((BhFormula.validOnFrame_iff _ _).mp hval pV nV q₀)

/-- Completeness of `Bh` with respect to countable `DLBWE` frames in any world universe `w`. -/
theorem bhProvable_iff_validOnCountableDLBWE [Countable P] [Countable Ω] [Infinite Ω]
    (φ : BhFormula P Ω) :
    BhProvable φ ↔ ∀ (W : Type w) [Countable W] [Nonempty W] (B : W → W → W → Prop),
      IsDLBWE B → φ.ValidOnFrame B := by
  refine ⟨fun hd _ _ _ _ hB ↦ hd.validOnFrame_of_isDLBWE hB, fun hval ↦ ?_⟩
  rw [bhProvable_iff_validOnRat]
  let encZ : ℤ → ℕ := fun | .ofNat n => 2 * n | .negSucc n => 2 * n + 1
  have hencZ : Function.Injective encZ := fun a b h ↦ by
    cases a <;> cases b <;> simp only [encZ] at h <;>
      first | omega | exact congrArg Int.ofNat (by omega)
  have _ : Countable ℚ := Function.Injective.countable
    (f := fun q : ℚ ↦ Nat.pair (encZ q.num) q.den) fun q₁ q₂ h ↦ by
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h; exact Rat.ext (hencZ h₁) h₂
  have _ : Countable (ULift.{w} ℚ) := (Equiv.ulift (α := ℚ)).injective.countable
  let B' : ULift.{w} ℚ → ULift.{w} ℚ → ULift.{w} ℚ → Prop :=
    fun x y z ↦ betweenOfLt x.down y.down z.down
  have hQ : IsDLBWE (betweenOfLt : ℚ → ℚ → ℚ → Prop) := isDLBWE_betweenOfLt (W := ℚ)
  have hB' : IsDLBWE B' := by
    refine ⟨⟨(isB1_iff _).mpr fun x y z h ↦ ?_, (isB2_iff _).mpr fun _ _ _ h ↦ hQ.symm h,
      (isB3_iff _).mpr fun _ _ _ h ↦ hQ.asym h,
      (isB4_iff _).mpr fun _ _ _ _ h₁ h₂ ↦ hQ.outerTrans h₁ h₂,
      (isB5_iff _).mpr fun _ _ _ _ h₁ h₂ ↦ hQ.innerTrans h₁ h₂,
      (isB6_iff _).mpr fun x y z hpd ↦ ?_, (isB7_iff _).mpr fun y ↦ ?_⟩,
      (isB8_iff _).mpr fun x z hxz ↦ ?_⟩
    · obtain ⟨hxy, hxz, hyz⟩ := (pairwiseDistinct_iff _ _ _).mp (hQ.distinct h)
      exact (pairwiseDistinct_iff _ _ _).mpr ⟨fun e ↦ hxy (congrArg ULift.down e),
        fun e ↦ hxz (congrArg ULift.down e), fun e ↦ hyz (congrArg ULift.down e)⟩
    · obtain ⟨hxy, hxz, hyz⟩ := (pairwiseDistinct_iff _ _ _).mp hpd
      exact hQ.linear ((pairwiseDistinct_iff _ _ _).mpr ⟨fun e ↦ hxy (ULift.ext e),
        fun e ↦ hxz (ULift.ext e), fun e ↦ hyz (ULift.ext e)⟩)
    · obtain ⟨x, z, h⟩ := hQ.unbounded y.down; exact ⟨ULift.up x, ULift.up z, h⟩
    · obtain ⟨y, h⟩ := (isB8_iff _).mp hQ.b8 x.down z.down fun e ↦ hxz (ULift.ext e)
      exact ⟨ULift.up y, h⟩
  exact (BhFormula.validOnFrame_equiv_iff Equiv.ulift (fun _ _ _ ↦ Iff.rfl) φ).mp
    (hval (ULift.{w} ℚ) B' hB')

/-- Soundness and completeness of `Bh` with respect to the class `DLBWE` in any world universe
`w`. -/
theorem bhProvable_iff_validOnDLBWE [Countable P] [Countable Ω] [Infinite Ω] (φ : BhFormula P Ω) :
    BhProvable φ ↔ ∀ (W : Type w) [Nonempty W] (B : W → W → W → Prop),
      IsDLBWE B → φ.ValidOnFrame B :=
  ⟨fun hd _ _ _ hB ↦ hd.validOnFrame_of_isDLBWE hB,
    fun hval ↦ (bhProvable_iff_validOnCountableDLBWE φ).mpr fun W _ _ B hB ↦ hval W B hB⟩

/-- Corollary 7.11 stated directly for $\mathcal{H}_\beta(@)$ formulas in
`PolyFormula betaType P Ω`. -/
theorem polyFormula_validOnRat_iff_bhProvable [Countable P] [Countable Ω] [Infinite Ω]
    {φ : PolyFormula betaType P Ω} (hφ : φ.IsHybridAt) :
    ValidOnFrame (Frame.ofBetweenness (betweenOfLt : ℚ → ℚ → ℚ → Prop)) φ ↔
      BhProvable (φ.toBh hφ) := by
  rw [← PolyFormula.validOnFrame_toBh_iff (betweenOfLt : ℚ → ℚ → ℚ → Prop) hφ,
    bhProvable_iff_validOnRat]

end CanonicalModelAndCompleteness

end Papers.arxiv_2410_20837

end
