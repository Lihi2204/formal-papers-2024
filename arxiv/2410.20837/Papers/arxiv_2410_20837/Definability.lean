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
public import Papers.arxiv_2410_20837.GoldblattThomason
public import Papers.arxiv_2410_20837.NonDefinability
public import Papers.arxiv_2410_20837.BhCalculus
public import Papers.arxiv_2410_20837.BhCompleteness

import Mathlib.Data.Fintype.Fin

/-!
# Hybrid Definability and Frame Correspondences in Extended Languages

This module formalizes Section 5 ("Definability in extended languages")
of Gruszczyński--Zhao (`arXiv:2410.20837v1`), establishing pure hybrid and modal correspondences for
`(B1)`--`(B8)`, standalone correspondence analyses and `Fin 4` counterexamples for `(HB4)` and
`(HB5)`, pure `@`-definability of `LBWE` and `DLBWE`, and Theorem 5.1 equating `@`-definability of
`DLBWE` with relative `@`-definability of `(B8)` on `LBWE`, under standard Lean axioms.

## Main declarations

- `IsPureHybridAtDefinableOn`, `isPureHybridAtDefinableOn_def`, `isPureHybridAtDefinableOn_iff`,
  `IsPureHybridAtDefinableOn.isHybridAtDefinableOn`,
  `IsPureHybridAtDefinableOn.isPureHybridAtExDefinableOn`,
  `IsModalDefinableOn.isHybridAtDefinableOn`: pure $\mathcal{H}_\tau(@)$-definability.
- `polyMB2`, `polyHB8`, `BhFormula.axHB4Direct`, `BhFormula.axHB5Direct`, `BhFormula.axHB6Full`:
  modal symmetry `(HB2_m)`, pure `(@, E)` density `(HB8)`, direct standalone pure `@`
  correspondents for `(B4)` and `(B5)`, and six-disjunct pure `@` linearity.
- `validOnFrame_axHB1_iff_isB1`, `validOnFrame_axHB2_iff_isB2`, `validOnFrame_polyMB2_iff_isB2`,
  `validOnFrame_axHB3_iff_isB3`, `validOnFrame_axHB4_iff_isB4_and_b4Prime`,
  `validOnFrame_axHB4_iff_isB4_of_isB2`, `validOnFrame_axHB4Direct_iff_isB4`,
  `validOnFrame_axHB5_iff`, `validOnFrame_axHB5_iff_isB5_of_isB2_isB4`,
  `validOnFrame_axHB5Direct_iff_isB5`, `validOnFrame_axHB6_iff_isB6`,
  `validOnFrame_axHB6Full_iff_isB6Full`, `validOnFrame_axHB7_iff_isB7`,
  `validOnFrame_polyHB8_iff_isB8`: frame correspondence theorems.
- `errata_isB4_not_validOnFrame_axHB4`, `errata_isB2_isB5_not_validOnFrame_axHB5`,
  `errata_validOnFrame_axHB5_not_isB5`: `Fin 4` separation witnesses for standalone `(HB4)`/`(HB5)`.
- `isPureHybridAtDefinableOn_b1FrameClass`--`isPureHybridAtDefinableOn_b7FrameClass`,
  `isPureHybridAtDefinableOn_b6FullFrameClass`, `isModalDefinableOn_b2FrameClass`,
  `isModalDefinableOn_b7FrameClass`, `isPureHybridAtExDefinableOn_b8FrameClass`,
  `isPureHybridAtDefinableOn_lbweFrameClass`, `isHybridAtDefinableOn_lbweFrameClass`,
  `isHybridAtDefinableOn_dlbweFrameClass_iff`, `isPureHybridAtDefinableOn_dlbweFrameClass`,
  `isHybridAtDefinableOn_dlbweFrameClass`: definability theorems and Theorem 5.1.

## Source correspondence & errata

- Section 5 (`main.tex:745-776`): `\eqref{HB1}`--`\eqref{HB8}`, `\eqref{MB2}`, and Theorem 5.1
  (`\label{th:density-definable-abstract}`, `main.tex:771-776`).
- Standalone `\eqref{HB4}` (`main.tex:749`) characterizes `IsB4` plus `(B4')` (refuted by
  `hb4ErrataRel` on `Fin 4` without `IsB2`); standalone `\eqref{HB5}` (`main.tex:750`) uses a
  left-shared endpoint (refuted by `hb5SymErrataRel` without `IsB4`, and vacuously validated by
  `hb5AsymErrataRel` without `IsB2`). `axHB4Direct` and `axHB5Direct` define `(B4)` and `(B5)` on
  all frames unconditionally.
-/

public section

namespace Papers.arxiv_2410_20837

universe u v v' w

/-! ### Pure $\mathcal{H}_\tau(@)$-definability and fragment inclusions -/

section PureHybridAtDefinability

variable {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}

/-- Pure $\mathcal{H}_\tau(@)$-definability of a frame class `K`. -/
def IsPureHybridAtDefinableOn (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') : Prop :=
  ∃ Φ : Set (PolyFormula τ P Ω), (∀ φ ∈ Φ, φ.IsPureHybridAt) ∧
    ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ

theorem isPureHybridAtDefinableOn_def (K : Set (Frame.{u, w} τ)) (P : Type v) (Ω : Type v') :
    IsPureHybridAtDefinableOn K P Ω = (∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsPureHybridAt) ∧ ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ) := by rfl

@[simp, grind =] theorem isPureHybridAtDefinableOn_iff {K : Set (Frame.{u, w} τ)} {P : Type v}
    {Ω : Type v'} :
    IsPureHybridAtDefinableOn K P Ω ↔ ∃ Φ : Set (PolyFormula τ P Ω),
      (∀ φ ∈ Φ, φ.IsPureHybridAt) ∧ ∀ F : Frame.{u, w} τ, F ∈ K ↔ ValidOnFrameSet F Φ := by rfl

theorem IsPureHybridAtDefinableOn.isHybridAtDefinableOn {K : Set (Frame.{u, w} τ)}
    (h : IsPureHybridAtDefinableOn K P Ω) : IsHybridAtDefinableOn K P Ω := by
  obtain ⟨Φ, hΦ, hK⟩ := h
  exact isHybridAtDefinableOn_iff.mpr
    ⟨Φ, fun φ hφ ↦ ((PolyFormula.isPureHybridAt_iff φ).mp (hΦ φ hφ)).2, hK⟩

theorem IsPureHybridAtDefinableOn.isPureHybridAtExDefinableOn {K : Set (Frame.{u, w} τ)}
    (h : IsPureHybridAtDefinableOn K P Ω) : IsPureHybridAtExDefinableOn K P Ω := by
  obtain ⟨Φ, hΦ, hK⟩ := h
  exact isPureHybridAtExDefinableOn_iff.mpr
    ⟨Φ, fun φ hφ ↦ ((PolyFormula.isPureHybridAt_iff φ).mp (hΦ φ hφ)).1, hK⟩

theorem IsModalDefinableOn.isHybridAtDefinableOn {K : Set (Frame.{u, w} τ)}
    (h : IsModalDefinableOn K P Ω) : IsHybridAtDefinableOn K P Ω := by
  obtain ⟨Φ, hΦ, hK⟩ := isModalDefinableOn_iff.mp h
  exact isHybridAtDefinableOn_iff.mpr ⟨Φ, fun φ hφ ↦ (hΦ φ hφ).isHybridAt, hK⟩

end PureHybridAtDefinability

/-! ### Extended-language formulas and internal helpers -/

section FormulasAndHelpers

/-- Direct standalone pure `@`-correspondent for outer transitivity (`IsB4`). -/
def BhFormula.axHB4Direct {P : Type v} {Ω : Type v'} (i j k l : Ω) : BhFormula P Ω :=
  ((BhFormula.at j (.bmod (.nom i) (.nom k))).and (BhFormula.at k (.bmod (.nom j) (.nom l)))).imp
    (BhFormula.at j (.bmod (.nom i) (.nom l)))

theorem BhFormula.axHB4Direct_def {P : Type v} {Ω : Type v'} (i j k l : Ω) :
    (BhFormula.axHB4Direct i j k l : BhFormula P Ω) =
      ((BhFormula.at j (.bmod (.nom i) (.nom k))).and
        (BhFormula.at k (.bmod (.nom j) (.nom l)))).imp
        (BhFormula.at j (.bmod (.nom i) (.nom l))) := by rfl

@[simp] theorem BhFormula.isPure_axHB4Direct {P : Type v} {Ω : Type v'} (i j k l : Ω) :
    (BhFormula.axHB4Direct i j k l : BhFormula P Ω).IsPure := by simp [BhFormula.axHB4Direct_def]

/-- Direct standalone pure `@`-correspondent for inner transitivity (`IsB5`). -/
def BhFormula.axHB5Direct {P : Type v} {Ω : Type v'} (i j k l : Ω) : BhFormula P Ω :=
  ((BhFormula.at j (.bmod (.nom i) (.nom k))).and (BhFormula.at l (.bmod (.nom j) (.nom k)))).imp
    (BhFormula.at j (.bmod (.nom i) (.nom l)))

theorem BhFormula.axHB5Direct_def {P : Type v} {Ω : Type v'} (i j k l : Ω) :
    (BhFormula.axHB5Direct i j k l : BhFormula P Ω) =
      ((BhFormula.at j (.bmod (.nom i) (.nom k))).and
        (BhFormula.at l (.bmod (.nom j) (.nom k)))).imp
        (BhFormula.at j (.bmod (.nom i) (.nom l))) := by rfl

@[simp] theorem BhFormula.isPure_axHB5Direct {P : Type v} {Ω : Type v'} (i j k l : Ω) :
    (BhFormula.axHB5Direct i j k l : BhFormula P Ω).IsPure := by simp [BhFormula.axHB5Direct_def]

/-- Standalone six-disjunct pure `@`-correspondent for linearity (`IsB6Full`). -/
def BhFormula.axHB6Full {P : Type v} {Ω : Type v'} (i j k : Ω) : BhFormula P Ω :=
  ((BhFormula.at i (.nom j)).neg.and
    ((BhFormula.at i (.nom k)).neg.and (BhFormula.at k (.nom j)).neg)).imp
    ((BhFormula.at j (.bmod (.nom i) (.nom k))).or
      ((BhFormula.at k (.bmod (.nom i) (.nom j))).or
        ((BhFormula.at i (.bmod (.nom j) (.nom k))).or
          ((BhFormula.at k (.bmod (.nom j) (.nom i))).or
            ((BhFormula.at i (.bmod (.nom k) (.nom j))).or
              (BhFormula.at j (.bmod (.nom k) (.nom i))))))))

theorem BhFormula.axHB6Full_def {P : Type v} {Ω : Type v'} (i j k : Ω) :
    (BhFormula.axHB6Full i j k : BhFormula P Ω) =
      ((BhFormula.at i (.nom j)).neg.and
        ((BhFormula.at i (.nom k)).neg.and (BhFormula.at k (.nom j)).neg)).imp
        ((BhFormula.at j (.bmod (.nom i) (.nom k))).or
          ((BhFormula.at k (.bmod (.nom i) (.nom j))).or
            ((BhFormula.at i (.bmod (.nom j) (.nom k))).or
              ((BhFormula.at k (.bmod (.nom j) (.nom i))).or
                ((BhFormula.at i (.bmod (.nom k) (.nom j))).or
                  (BhFormula.at j (.bmod (.nom k) (.nom i)))))))) := by rfl

@[simp] theorem BhFormula.isPure_axHB6Full {P : Type v} {Ω : Type v'} (i j k : Ω) :
    (BhFormula.axHB6Full i j k : BhFormula P Ω).IsPure := by simp [BhFormula.axHB6Full_def]

/-- Modal symmetry schema `B(φ, ψ) → B(ψ, φ)` for outer symmetry (`IsB2`). -/
def polyMB2 {P : Type v} {Ω : Type v'} (φ ψ : PolyFormula betaType P Ω) :
    PolyFormula betaType P Ω :=
  PolyFormula.imp (.bmod φ ψ) (.bmod ψ φ)

theorem polyMB2_def {P : Type v} {Ω : Type v'} (φ ψ : PolyFormula betaType P Ω) :
    polyMB2 φ ψ = PolyFormula.imp (.bmod φ ψ) (.bmod ψ φ) := by rfl

@[simp, grind =] theorem isModalOnly_polyMB2 {P : Type v} {Ω : Type v'}
    {φ ψ : PolyFormula betaType P Ω} :
    (polyMB2 φ ψ).IsModalOnly ↔ φ.IsModalOnly ∧ ψ.IsModalOnly := by
  rw [polyMB2_def]; simp only [PolyFormula.isModalOnly_imp, PolyFormula.isModalOnly_bmod]; tauto

@[simp, grind =] theorem isHybridAt_polyMB2 {P : Type v} {Ω : Type v'}
    {φ ψ : PolyFormula betaType P Ω} :
    (polyMB2 φ ψ).IsHybridAt ↔ φ.IsHybridAt ∧ ψ.IsHybridAt := by
  rw [polyMB2_def]; simp only [PolyFormula.isHybridAt_imp, PolyFormula.isHybridAt_bmod]; tauto

/-- Pure $\mathcal{H}_\beta(@, \mathsf{E})$ formula `¬ @_i j → E ⟨B⟩(i, j)` for density (`IsB8`). -/
def polyHB8 {P : Type v} {Ω : Type v'} (i j : Ω) : PolyFormula betaType P Ω :=
  PolyFormula.imp (.neg (.at i (.nom j))) (.ex (.bmod (.nom i) (.nom j)))

theorem polyHB8_def {P : Type v} {Ω : Type v'} (i j : Ω) :
    (polyHB8 i j : PolyFormula betaType P Ω) =
      PolyFormula.imp (.neg (.at i (.nom j))) (.ex (.bmod (.nom i) (.nom j))) := by rfl

@[simp] theorem isPure_polyHB8 {P : Type v} {Ω : Type v'} (i j : Ω) :
    (polyHB8 i j : PolyFormula betaType P Ω).IsPure := by simp [polyHB8_def]

private theorem validOnFrame_toPoly_iff_toBetweenness {P : Type v} {Ω : Type v'}
    (F : Frame.{0, w} betaType) (φ : BhFormula P Ω) :
    ValidOnFrame F φ.toPoly ↔ φ.ValidOnFrame F.toBetweenness := by
  conv_lhs => rw [← Frame.ofBetweenness_toBetweenness F]
  exact BhFormula.validOnFrame_toPoly_iff F.toBetweenness φ

private theorem toPoly_isPureHybridAt_of_isPure {P : Type v} {Ω : Type v'}
    {φ : BhFormula P Ω} (h : φ.IsPure) : φ.toPoly.IsPureHybridAt :=
  (PolyFormula.isPureHybridAt_iff φ.toPoly).mpr
    ⟨(BhFormula.toPoly_isPure_iff φ).mpr h, BhFormula.toPoly_isHybridAt φ⟩

private theorem rel_ite_iff_toBetweenness (F : Frame.{0, w} betaType) (x w y : F.World) :
    F.rel PUnit.unit w (fun j ↦ if j = 0 then x else y) ↔ F.toBetweenness x w y := by
  rw [show (fun j : Fin 2 ↦ if j = 0 then x else y) = ![x, y] from
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]

private theorem exists_nomVal3 {Ω : Type v'} {W : Type w} {i j k : Ω}
    (hd : PairwiseDistinct i j k) (x y z : W) :
    ∃ nV : Ω → W, nV i = x ∧ nV j = y ∧ nV k = z := by
  classical
  obtain ⟨hij, hik, hjk⟩ := (pairwiseDistinct_iff i j k).mp hd
  refine ⟨fun m ↦ if m = i then x else if m = j then y else z, by simp, ?_, ?_⟩
  · simp [hij.symm]
  · simp [hik.symm, hjk.symm]

private theorem exists_nomVal4 {Ω : Type v'} {W : Type w} {f : Fin 4 → Ω}
    (hf : Function.Injective f) (x y z u : W) :
    ∃ nV : Ω → W, nV (f 0) = x ∧ nV (f 1) = y ∧ nV (f 2) = z ∧ nV (f 3) = u := by
  classical
  refine ⟨fun m ↦ if m = f 0 then x else if m = f 1 then y else if m = f 2 then z else u,
    by simp, ?_, ?_, ?_⟩ <;> simp [hf.eq_iff]

private theorem exists_fin4_injective_of_infinite (Ω : Type v') [Infinite Ω] :
    ∃ f : Fin 4 → Ω, Function.Injective f := by
  obtain ⟨a₀, _⟩ := (Set.infinite_univ (α := Ω)).nonempty
  obtain ⟨a₁, _, ha₁⟩ := (Set.infinite_univ.sdiff (Set.finite_singleton a₀)).nonempty
  obtain ⟨a₂, _, ha₂⟩ :=
    (Set.infinite_univ.sdiff ((Set.finite_singleton a₀).insert a₁)).nonempty
  obtain ⟨a₃, _, ha₃⟩ :=
    (Set.infinite_univ.sdiff (((Set.finite_singleton a₀).insert a₁).insert a₂)).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at ha₁ ha₂ ha₃
  refine ⟨fun i ↦ match i with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃,
    fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;> grind

private theorem exists_triple_of_fin4 {Ω : Type v'} (h : ∃ f : Fin 4 → Ω, Function.Injective f) :
    ∃ i j k : Ω, PairwiseDistinct i j k := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f 0, f 1, f 2, (pairwiseDistinct_iff _ _ _).mpr
    ⟨hf.ne (by decide), hf.ne (by decide), hf.ne (by decide)⟩⟩

private theorem exists_triple_of_infinite (Ω : Type v') [Infinite Ω] :
    ∃ i j k : Ω, PairwiseDistinct i j k :=
  exists_triple_of_fin4 (exists_fin4_injective_of_infinite Ω)

private theorem mkPureHybridAtDef3 {P : Type v} {Ω : Type v'} {K : Set (Frame.{0, w} betaType)}
    (ax : Ω → Ω → Ω → BhFormula P Ω) (hpure : ∀ i j k, (ax i j k).IsPure)
    (hcorr : ∀ F : Frame.{0, w} betaType,
      F ∈ K ↔ ∀ i j k : Ω, (ax i j k).ValidOnFrame F.toBetweenness) :
    IsPureHybridAtDefinableOn K P Ω := by
  refine ⟨{φ | ∃ i j k : Ω, φ = (ax i j k).toPoly}, ?_, fun F ↦ ?_⟩
  · rintro _ ⟨i, j, k, rfl⟩; exact toPoly_isPureHybridAt_of_isPure (hpure i j k)
  · rw [hcorr F, validOnFrameSet_iff]
    refine ⟨fun h φ hφ ↦ ?_, fun h i j k ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp (h (ax i j k).toPoly ⟨i, j, k, rfl⟩)⟩
    rcases hφ with ⟨i, j, k, rfl⟩
    exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (h i j k)

private theorem mkPureHybridAtDef4 {P : Type v} {Ω : Type v'} {K : Set (Frame.{0, w} betaType)}
    (ax : Ω → Ω → Ω → Ω → BhFormula P Ω) (hpure : ∀ i j k l, (ax i j k l).IsPure)
    (hcorr : ∀ F : Frame.{0, w} betaType,
      F ∈ K ↔ ∀ i j k l : Ω, (ax i j k l).ValidOnFrame F.toBetweenness) :
    IsPureHybridAtDefinableOn K P Ω := by
  refine ⟨{φ | ∃ i j k l : Ω, φ = (ax i j k l).toPoly}, ?_, fun F ↦ ?_⟩
  · rintro _ ⟨i, j, k, l, rfl⟩; exact toPoly_isPureHybridAt_of_isPure (hpure i j k l)
  · rw [hcorr F, validOnFrameSet_iff]
    refine ⟨fun h φ hφ ↦ ?_, fun h i j k l ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp (h (ax i j k l).toPoly ⟨i, j, k, l, rfl⟩)⟩
    rcases hφ with ⟨i, j, k, l, rfl⟩
    exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (h i j k l)

end FormulasAndHelpers

/-! ### Correspondence and definability for `(HB1)`, `(HB2)`, `(HB2_m)`, and `(HB3)` -/

section CorrespondencesB1ToB3

variable {P : Type v} {Ω : Type v'} {W : Type w}

/-- Fixed-nominal correspondence between `axHB1 i j k` and strictness `IsB1`. -/
theorem validOnFrame_axHB1_iff_isB1_of_pairwiseDistinct {B : W → W → W → Prop} {i j k : Ω}
    (hd : PairwiseDistinct i j k) :
    (BhFormula.axHB1 i j k : BhFormula P Ω).ValidOnFrame B ↔ IsB1 B := by
  refine ⟨fun hv ↦ ?_, fun h1 ↦ validOnFrame_axHB1_of_isB1 h1 i j k⟩
  rw [isB1_iff]; intro x y z hxyz
  obtain ⟨nV, hni, hnj, hnk⟩ := exists_nomVal3 hd y x z
  have hw := (BhFormula.validOnFrame_iff B _).mp hv (fun _ ↦ ∅) nV x
  rw [BhFormula.axHB1_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_neg,
    BhFormula.satisfies_at, BhFormula.satisfies_bmod, BhFormula.satisfies_nom,
    hni, hnj, hnk] at hw
  obtain ⟨hyx, hyz, hzx⟩ := hw ⟨x, z, rfl, rfl, hxyz⟩
  exact (pairwiseDistinct_iff x y z).mpr ⟨Ne.symm hyx, Ne.symm hzx, hyz⟩

/-- Schema correspondence between `(HB1)` and `IsB1` given three distinct nominals. -/
theorem validOnFrame_axHB1_iff_isB1 {B : W → W → W → Prop}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    (∀ i j k : Ω, (BhFormula.axHB1 i j k : BhFormula P Ω).ValidOnFrame B) ↔ IsB1 B := by
  obtain ⟨i₀, j₀, k₀, hd⟩ := hΩ
  exact ⟨fun h ↦ (validOnFrame_axHB1_iff_isB1_of_pairwiseDistinct hd).mp (h i₀ j₀ k₀),
    fun h1 i j k ↦ validOnFrame_axHB1_of_isB1 h1 i j k⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b1FrameClass` given three distinct nominals. -/
theorem isPureHybridAtDefinableOn_b1FrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    IsPureHybridAtDefinableOn (b1FrameClass.{w}) P Ω :=
  mkPureHybridAtDef3 BhFormula.axHB1 BhFormula.isPure_axHB1 fun _ ↦
    mem_b1FrameClass_iff.trans (validOnFrame_axHB1_iff_isB1 hΩ).symm

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b1FrameClass` over an infinite nominal supply. -/
theorem isPureHybridAtDefinableOn_b1FrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (b1FrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_b1FrameClass_of_exists P (exists_triple_of_infinite Ω)

/-- Fixed-nominal correspondence between `axHB2 i j` and outer symmetry `IsB2`. -/
theorem validOnFrame_axHB2_iff_isB2_of_ne {B : W → W → W → Prop} {i j : Ω} (hij : i ≠ j) :
    (BhFormula.axHB2 i j : BhFormula P Ω).ValidOnFrame B ↔ IsB2 B := by
  classical
  refine ⟨fun hv ↦ ?_, fun h2 ↦ validOnFrame_axHB2_of_isB2 h2 i j⟩
  rw [isB2_iff]; intro x y z hxyz
  let nV : Ω → W := fun m ↦ if m = i then x else z
  have hw := (BhFormula.validOnFrame_iff B _).mp hv (fun _ ↦ ∅) nV y
  rw [BhFormula.axHB2_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_bmod, BhFormula.satisfies_nom,
    show nV i = x by simp [nV], show nV j = z by simp [nV, hij.symm]] at hw
  rcases hw ⟨x, z, rfl, rfl, hxyz⟩ with ⟨_, _, rfl, rfl, hzyx⟩
  exact hzyx

/-- Schema correspondence between `(HB2)` and `IsB2` over a nontrivial nominal supply. -/
theorem validOnFrame_axHB2_iff_isB2 [Nontrivial Ω] {B : W → W → W → Prop} :
    (∀ i j : Ω, (BhFormula.axHB2 i j : BhFormula P Ω).ValidOnFrame B) ↔ IsB2 B := by
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne Ω
  exact ⟨fun h ↦ (validOnFrame_axHB2_iff_isB2_of_ne hij).mp (h i₀ j₀),
    fun h2 i j ↦ validOnFrame_axHB2_of_isB2 h2 i j⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b2FrameClass` over a nontrivial nominal supply. -/
theorem isPureHybridAtDefinableOn_b2FrameClass (P : Type v) (Ω : Type v') [Nontrivial Ω] :
    IsPureHybridAtDefinableOn (b2FrameClass.{w}) P Ω := by
  refine ⟨{φ | ∃ i j : Ω, φ = (BhFormula.axHB2 i j).toPoly}, ?_, fun F ↦ ?_⟩
  · rintro _ ⟨i, j, rfl⟩; exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB2 i j)
  · rw [mem_b2FrameClass_iff, ← validOnFrame_axHB2_iff_isB2 (P := P) (Ω := Ω), validOnFrameSet_iff]
    refine ⟨fun h φ hφ ↦ ?_, fun h i j ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp (h (BhFormula.axHB2 i j).toPoly ⟨i, j, rfl⟩)⟩
    rcases hφ with ⟨i, j, rfl⟩
    exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (h i j)

/-- Every `IsB2` frame validates the modal symmetry schema `polyMB2 φ ψ` for all formulas. -/
theorem validOnFrame_polyMB2_of_isB2 {F : Frame.{0, w} betaType} (h2 : IsB2 F.toBetweenness)
    (φ ψ : PolyFormula betaType P Ω) : ValidOnFrame F (polyMB2 φ ψ) := by
  rw [validOnFrame_iff]; intro V w
  rw [polyMB2_def, PolyFormula.satisfies_imp, PolyFormula.satisfies_bmod,
    PolyFormula.satisfies_bmod]
  rintro ⟨x, y, hrel, hx, hy⟩
  exact ⟨y, x, (rel_ite_iff_toBetweenness F y w x).mpr
    ((isB2_iff _).mp h2 x w y ((rel_ite_iff_toBetweenness F x w y).mp hrel)), hy, hx⟩

/-- Fixed-variable correspondence between `polyMB2 (.var p) (.var q)` (`p ≠ q`) and `IsB2`. -/
theorem validOnFrame_polyMB2_var_iff_isB2 {F : Frame.{0, w} betaType} {p q : P} (hpq : p ≠ q) :
    ValidOnFrame F (polyMB2 (.var p) (.var q) : PolyFormula betaType P Ω) ↔
      IsB2 F.toBetweenness := by
  classical
  refine ⟨fun hv ↦ ?_, fun h2 ↦ validOnFrame_polyMB2_of_isB2 h2 (.var p) (.var q)⟩
  rw [isB2_iff]; intro x y z hxyz
  let V : Valuation F P Ω := ⟨fun r ↦ if r = p then {x} else {z}, fun _ ↦ x⟩
  have hVp : V.propVal p = {x} := by simp [V]
  have hVq : V.propVal q = {z} := by simp [V, hpq.symm]
  have hw := validOnFrame_iff.mp hv V y
  rw [polyMB2_def, PolyFormula.satisfies_imp, PolyFormula.satisfies_bmod,
    PolyFormula.satisfies_bmod] at hw
  obtain ⟨a, b, hrel, ha, hb⟩ := hw ⟨x, z, (rel_ite_iff_toBetweenness F x y z).mpr hxyz,
    by simp [hVp], by simp [hVq]⟩
  simp only [PolyFormula.satisfies_var, hVq, hVp, Set.mem_singleton_iff] at ha hb
  rw [ha, hb] at hrel
  exact (rel_ite_iff_toBetweenness F z y x).mp hrel

/-- Modal schema correspondence between `polyMB2` and `IsB2` over two distinct variables. -/
theorem validOnFrame_polyMB2_iff_isB2 [Nontrivial P] {F : Frame.{0, w} betaType} :
    (∀ φ ψ : PolyFormula betaType P Ω, φ.IsModalOnly → ψ.IsModalOnly →
      ValidOnFrame F (polyMB2 φ ψ)) ↔ IsB2 F.toBetweenness := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  exact ⟨fun h ↦ (validOnFrame_polyMB2_var_iff_isB2 (Ω := Ω) hpq).mp
      (h (.var p) (.var q) (PolyFormula.isModalOnly_var p) (PolyFormula.isModalOnly_var q)),
    fun h2 φ ψ _ _ ↦ validOnFrame_polyMB2_of_isB2 h2 φ ψ⟩

/-- Modal $\mathcal{L}_\beta$-definability of `b2FrameClass` over a nontrivial variable supply. -/
theorem isModalDefinableOn_b2FrameClass (P : Type v) [Nontrivial P] (Ω : Type v') :
    IsModalDefinableOn (b2FrameClass.{w}) P Ω := by
  rw [isModalDefinableOn_iff]
  refine ⟨{χ | ∃ φ ψ : PolyFormula betaType P Ω,
      φ.IsModalOnly ∧ ψ.IsModalOnly ∧ χ = polyMB2 φ ψ}, ?_, fun F ↦ ?_⟩
  · rintro _ ⟨φ, ψ, hφ, hψ, rfl⟩; exact isModalOnly_polyMB2.mpr ⟨hφ, hψ⟩
  · rw [mem_b2FrameClass_iff, ← validOnFrame_polyMB2_iff_isB2 (P := P) (Ω := Ω),
      validOnFrameSet_iff]
    refine ⟨fun h χ hχ ↦ ?_, fun h φ ψ hφ hψ ↦ h (polyMB2 φ ψ) ⟨φ, ψ, hφ, hψ, rfl⟩⟩
    rcases hχ with ⟨φ, ψ, hφ, hψ, rfl⟩
    exact h φ ψ hφ hψ

/-- Fixed-nominal correspondence between `axHB3 i j k` and second-third asymmetry `IsB3`. -/
theorem validOnFrame_axHB3_iff_isB3_of_pairwiseDistinct {B : W → W → W → Prop} {i j k : Ω}
    (hd : PairwiseDistinct i j k) :
    (BhFormula.axHB3 i j k : BhFormula P Ω).ValidOnFrame B ↔ IsB3 B := by
  refine ⟨fun hv ↦ ?_, fun h3 ↦ validOnFrame_axHB3_of_isB3 h3 i j k⟩
  rw [isB3_iff]; intro x y z hxyz hxzy
  obtain ⟨nV, hni, hnj, hnk⟩ := exists_nomVal3 hd x y z
  have hw := (BhFormula.validOnFrame_iff B _).mp hv (fun _ ↦ ∅) nV x
  rw [BhFormula.axHB3_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_neg, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hni, hnj, hnk] at hw
  exact hw ⟨x, z, rfl, rfl, hxyz⟩ ⟨x, y, rfl, rfl, hxzy⟩

/-- Schema correspondence between `(HB3)` and `IsB3` given three distinct nominals. -/
theorem validOnFrame_axHB3_iff_isB3 {B : W → W → W → Prop}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    (∀ i j k : Ω, (BhFormula.axHB3 i j k : BhFormula P Ω).ValidOnFrame B) ↔ IsB3 B := by
  obtain ⟨i₀, j₀, k₀, hd⟩ := hΩ
  exact ⟨fun h ↦ (validOnFrame_axHB3_iff_isB3_of_pairwiseDistinct hd).mp (h i₀ j₀ k₀),
    fun h3 i j k ↦ validOnFrame_axHB3_of_isB3 h3 i j k⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b3FrameClass` given three distinct nominals. -/
theorem isPureHybridAtDefinableOn_b3FrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    IsPureHybridAtDefinableOn (b3FrameClass.{w}) P Ω :=
  mkPureHybridAtDef3 BhFormula.axHB3 BhFormula.isPure_axHB3 fun _ ↦
    mem_b3FrameClass_iff.trans (validOnFrame_axHB3_iff_isB3 hΩ).symm

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b3FrameClass` over an infinite nominal supply. -/
theorem isPureHybridAtDefinableOn_b3FrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (b3FrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_b3FrameClass_of_exists P (exists_triple_of_infinite Ω)

end CorrespondencesB1ToB3

/-! ### Correspondence, `Fin 4` errata counterexamples, and direct definability for `(HB4)` -/

section CorrespondenceAndErrataHB4

variable {P : Type v} {Ω : Type v'} {W : Type w}

/-- Exact condition characterized by `(HB4)` over four distinct nominals: `IsB4` together with
dual outer transitivity `B x y z → B y z u → B x z u`. -/
theorem validOnFrame_axHB4_iff_isB4_and_b4Prime {B : W → W → W → Prop}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    (∀ i j k l : Ω, (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B) ↔
      (IsB4 B ∧ ∀ x y z u : W, B x y z → B y z u → B x z u) := by
  obtain ⟨f, hf⟩ := hΩ; rw [isB4_iff]
  refine ⟨fun hv ↦ ?_, fun ⟨h4, h4'⟩ i j k l ↦ ?_⟩
  · have hboth : ∀ x y z u : W, B x y z → B y z u → B x y u ∧ B x z u := by
      intro x y z u hxyz hyzu
      obtain ⟨nV, hn0, hn1, hn2, hn3⟩ := exists_nomVal4 hf x y z u
      have hw := (BhFormula.validOnFrame_iff B _).mp (hv (f 0) (f 1) (f 2) (f 3)) (fun _ ↦ ∅) nV x
      rw [BhFormula.axHB4_def] at hw
      simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
        BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hn0, hn1, hn2, hn3] at hw
      rcases hw ⟨⟨x, z, rfl, rfl, hxyz⟩, ⟨y, u, rfl, rfl, hyzu⟩⟩ with
        ⟨⟨_, _, rfl, rfl, hxyu⟩, ⟨_, _, rfl, rfl, hxzu⟩⟩
      exact ⟨hxyu, hxzu⟩
    exact ⟨fun x y z u h1 h2 ↦ (hboth x y z u h1 h2).1,
      fun x y z u h1 h2 ↦ (hboth x y z u h1 h2).2⟩
  · rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB4_def]
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
    rintro ⟨⟨_, _, rfl, rfl, hb₁⟩, ⟨_, _, rfl, rfl, hb₂⟩⟩
    exact ⟨⟨_, _, rfl, rfl, h4 _ _ _ _ hb₁ hb₂⟩, ⟨_, _, rfl, rfl, h4' _ _ _ _ hb₁ hb₂⟩⟩

/-- Under outer symmetry `IsB2`, `(HB4)` is equivalent to `IsB4`. -/
theorem validOnFrame_axHB4_iff_isB4_of_isB2 {B : W → W → W → Prop}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) (h2 : IsB2 B) :
    (∀ i j k l : Ω, (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B) ↔ IsB4 B := by
  rw [validOnFrame_axHB4_iff_isB4_and_b4Prime hΩ]
  exact ⟨fun h ↦ h.1, fun h4 ↦ ⟨h4, fun _ _ _ _ hxyz hyzu ↦ b4_prime_of_b2_b4 h2 h4 hxyz hyzu⟩⟩

/-- Ternary relation `{(0, 1, 2), (1, 2, 3), (0, 1, 3)}` on `Fin 4` separating `IsB4` from
standalone validity of `(HB4)`. -/
def hb4ErrataRel (x y z : Fin 4) : Prop :=
  (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 3) ∨ (x = 0 ∧ y = 1 ∧ z = 3)

theorem hb4ErrataRel_def :
    hb4ErrataRel = fun x y z : Fin 4 ↦
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 3) ∨ (x = 0 ∧ y = 1 ∧ z = 3) := by rfl

@[simp, grind =] theorem hb4ErrataRel_iff (x y z : Fin 4) :
    hb4ErrataRel x y z ↔
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 3) ∨ (x = 0 ∧ y = 1 ∧ z = 3) := by rfl

/-- On `Fin 4`, `hb4ErrataRel` satisfies `IsB1`, `IsB3`, `IsB4`, and `IsB5`, yet refutes
`axHB4 0 1 2 3`. -/
theorem errata_isB4_not_validOnFrame_axHB4 (P : Type v) :
    IsB1 hb4ErrataRel ∧ IsB3 hb4ErrataRel ∧ IsB4 hb4ErrataRel ∧ IsB5 hb4ErrataRel ∧
      ¬ (BhFormula.axHB4 (0 : Fin 4) 1 2 3 : BhFormula P (Fin 4)).ValidOnFrame hb4ErrataRel := by
  refine ⟨by simp only [isB1_iff, pairwiseDistinct_iff, hb4ErrataRel_iff]; decide,
    by simp only [isB3_iff, hb4ErrataRel_iff]; decide,
    by simp only [isB4_iff, hb4ErrataRel_iff]; decide,
    by simp only [isB5_iff, hb4ErrataRel_iff]; decide, fun hv ↦ ?_⟩
  have hw := (BhFormula.validOnFrame_iff hb4ErrataRel _).mp hv (fun _ ↦ ∅) id 0
  rw [BhFormula.axHB4_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom, id_eq] at hw
  rcases (hw ⟨⟨0, 2, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩,
    ⟨1, 3, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩).2 with ⟨_, _, rfl, rfl, h023⟩
  rcases h023 with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> cases h

/-- Direct correspondence between `BhFormula.axHB4Direct` and `IsB4` on all frames without
assuming `IsB2`. -/
theorem validOnFrame_axHB4Direct_iff_isB4 {B : W → W → W → Prop}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    (∀ i j k l : Ω, (BhFormula.axHB4Direct i j k l : BhFormula P Ω).ValidOnFrame B) ↔ IsB4 B := by
  obtain ⟨f, hf⟩ := hΩ; rw [isB4_iff]
  refine ⟨fun hv x y z u hxyz hyzu ↦ ?_, fun h4 i j k l ↦ ?_⟩
  · obtain ⟨nV, hn0, hn1, hn2, hn3⟩ := exists_nomVal4 hf x y z u
    have hw := (BhFormula.validOnFrame_iff B _).mp (hv (f 0) (f 1) (f 2) (f 3)) (fun _ ↦ ∅) nV x
    rw [BhFormula.axHB4Direct_def] at hw
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hn0, hn1, hn2, hn3] at hw
    rcases hw ⟨⟨x, z, rfl, rfl, hxyz⟩, ⟨y, u, rfl, rfl, hyzu⟩⟩ with ⟨_, _, rfl, rfl, hxyu⟩
    exact hxyu
  · rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB4Direct_def]
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
    rintro ⟨⟨_, _, rfl, rfl, hb₁⟩, ⟨_, _, rfl, rfl, hb₂⟩⟩
    exact ⟨_, _, rfl, rfl, h4 _ _ _ _ hb₁ hb₂⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b4FrameClass` given four distinct nominals. -/
theorem isPureHybridAtDefinableOn_b4FrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    IsPureHybridAtDefinableOn (b4FrameClass.{w}) P Ω :=
  mkPureHybridAtDef4 BhFormula.axHB4Direct BhFormula.isPure_axHB4Direct fun _ ↦
    mem_b4FrameClass_iff.trans (validOnFrame_axHB4Direct_iff_isB4 hΩ).symm

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b4FrameClass` over an infinite nominal supply. -/
theorem isPureHybridAtDefinableOn_b4FrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (b4FrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_b4FrameClass_of_exists P (exists_fin4_injective_of_infinite Ω)

end CorrespondenceAndErrataHB4

/-! ### Correspondence, `Fin 4` errata counterexamples, and direct definability for `(HB5)` -/

section CorrespondenceAndErrataHB5

variable {P : Type v} {Ω : Type v'} {W : Type w}

/-- Exact left-shared-endpoint conjunction characterized by `(HB5)` over four distinct nominals. -/
theorem validOnFrame_axHB5_iff {B : W → W → W → Prop}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    (∀ i j k l : Ω, (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B) ↔
      ∀ x y z u : W, B x y z → B x u y → B x u z ∧ B u y z := by
  obtain ⟨f, hf⟩ := hΩ
  refine ⟨fun hv x y z u hxyz hxuy ↦ ?_, fun hcond i j k l ↦ ?_⟩
  · obtain ⟨nV, hn0, hn1, hn2, hn3⟩ := exists_nomVal4 hf x y z u
    have hw := (BhFormula.validOnFrame_iff B _).mp (hv (f 0) (f 1) (f 2) (f 3)) (fun _ ↦ ∅) nV x
    rw [BhFormula.axHB5_def] at hw
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hn0, hn1, hn2, hn3] at hw
    rcases hw ⟨⟨x, z, rfl, rfl, hxyz⟩, ⟨x, y, rfl, rfl, hxuy⟩⟩ with
      ⟨⟨_, _, rfl, rfl, hxuz⟩, ⟨_, _, rfl, rfl, huyz⟩⟩
    exact ⟨hxuz, huyz⟩
  · rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB5_def]
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
    rintro ⟨⟨_, _, rfl, rfl, hb₁⟩, ⟨_, _, rfl, rfl, hb₂⟩⟩
    obtain ⟨h₁, h₂⟩ := hcond _ _ _ _ hb₁ hb₂
    exact ⟨⟨_, _, rfl, rfl, h₁⟩, ⟨_, _, rfl, rfl, h₂⟩⟩

/-- Under `IsB2` and `IsB4`, `(HB5)` is equivalent to inner transitivity `IsB5`. -/
theorem validOnFrame_axHB5_iff_isB5_of_isB2_isB4 {B : W → W → W → Prop}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) (h2 : IsB2 B) (h4 : IsB4 B) :
    (∀ i j k l : Ω, (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B) ↔ IsB5 B := by
  refine ⟨fun hv ↦ ?_, fun h5 i j k l ↦ validOnFrame_axHB5_of_isB2_isB4_isB5 h2 h4 h5 i j k l⟩
  have hcond := (validOnFrame_axHB5_iff hΩ).mp hv
  have h2' := (isB2_iff B).mp h2
  rw [isB5_iff]; intro x y z u hxyz hyuz
  exact h2' _ _ _ (hcond z y x u (h2' _ _ _ hxyz) (h2' _ _ _ hyuz)).2

/-- Symmetric ternary relation `{(3,2,0), (0,2,3), (2,1,0), (0,1,2), (3,2,1), (1,2,3)}` on `Fin 4`
separating `IsB2 ∧ IsB5` from validity of `(HB5)` when `IsB4` fails. -/
def hb5SymErrataRel (x y z : Fin 4) : Prop :=
  (x = 3 ∧ y = 2 ∧ z = 0) ∨ (x = 0 ∧ y = 2 ∧ z = 3) ∨
  (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 2) ∨
  (x = 3 ∧ y = 2 ∧ z = 1) ∨ (x = 1 ∧ y = 2 ∧ z = 3)

theorem hb5SymErrataRel_def :
    hb5SymErrataRel = fun x y z : Fin 4 ↦
      (x = 3 ∧ y = 2 ∧ z = 0) ∨ (x = 0 ∧ y = 2 ∧ z = 3) ∨
      (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 2) ∨
      (x = 3 ∧ y = 2 ∧ z = 1) ∨ (x = 1 ∧ y = 2 ∧ z = 3) := by rfl

@[simp, grind =] theorem hb5SymErrataRel_iff (x y z : Fin 4) :
    hb5SymErrataRel x y z ↔
      (x = 3 ∧ y = 2 ∧ z = 0) ∨ (x = 0 ∧ y = 2 ∧ z = 3) ∨
      (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 2) ∨
      (x = 3 ∧ y = 2 ∧ z = 1) ∨ (x = 1 ∧ y = 2 ∧ z = 3) := by rfl

private local instance instDecidableHb5SymErrataRel (x y z : Fin 4) :
    Decidable (hb5SymErrataRel x y z) := by
  rw [hb5SymErrataRel_iff]; infer_instance

/-- On `Fin 4`, `hb5SymErrataRel` satisfies `IsB1`, `IsB2`, `IsB3`, and `IsB5`, yet refutes
`axHB5 0 2 3 1`. -/
theorem errata_isB2_isB5_not_validOnFrame_axHB5 (P : Type v) :
    IsB1 hb5SymErrataRel ∧ IsB2 hb5SymErrataRel ∧ IsB3 hb5SymErrataRel ∧ IsB5 hb5SymErrataRel ∧
      ¬ (BhFormula.axHB5 (0 : Fin 4) 2 3 1 : BhFormula P (Fin 4)).ValidOnFrame hb5SymErrataRel := by
  refine ⟨by simp only [isB1_iff, pairwiseDistinct_iff]; decide,
    by rw [isB2_iff]; decide, by rw [isB3_iff]; decide, by rw [isB5_iff]; decide, fun hv ↦ ?_⟩
  have hw := (BhFormula.validOnFrame_iff hb5SymErrataRel _).mp hv (fun _ ↦ ∅) id 0
  rw [BhFormula.axHB5_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom, id_eq] at hw
  have h023 : hb5SymErrataRel 0 2 3 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have h012 : hb5SymErrataRel 0 1 2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  rcases (hw ⟨⟨0, 3, rfl, rfl, h023⟩, ⟨0, 2, rfl, rfl, h012⟩⟩).1 with ⟨_, _, rfl, rfl, h013⟩
  exact absurd h013 (by decide)

/-- Asymmetric ternary relation `{(0, 1, 3), (1, 2, 3)}` on `Fin 4` validating `(HB5)` vacuously
while failing `IsB5`. -/
def hb5AsymErrataRel (x y z : Fin 4) : Prop :=
  (x = 0 ∧ y = 1 ∧ z = 3) ∨ (x = 1 ∧ y = 2 ∧ z = 3)

theorem hb5AsymErrataRel_def :
    hb5AsymErrataRel = fun x y z : Fin 4 ↦
      (x = 0 ∧ y = 1 ∧ z = 3) ∨ (x = 1 ∧ y = 2 ∧ z = 3) := by rfl

@[simp, grind =] theorem hb5AsymErrataRel_iff (x y z : Fin 4) :
    hb5AsymErrataRel x y z ↔ (x = 0 ∧ y = 1 ∧ z = 3) ∨ (x = 1 ∧ y = 2 ∧ z = 3) := by rfl

/-- On `Fin 4`, `hb5AsymErrataRel` satisfies `IsB1`, `IsB3`, and `IsB4`, and validates
`axHB5 i j k l` for every `i, j, k, l`, yet fails `IsB5`. -/
theorem errata_validOnFrame_axHB5_not_isB5 (P : Type v) (Ω : Type v') :
    IsB1 hb5AsymErrataRel ∧ IsB3 hb5AsymErrataRel ∧ IsB4 hb5AsymErrataRel ∧
      (∀ i j k l : Ω, (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame hb5AsymErrataRel) ∧
      ¬ IsB5 hb5AsymErrataRel := by
  refine ⟨by simp only [isB1_iff, pairwiseDistinct_iff, hb5AsymErrataRel_iff]; decide,
    by simp only [isB3_iff, hb5AsymErrataRel_iff]; decide,
    by simp only [isB4_iff, hb5AsymErrataRel_iff]; decide, fun i j k l ↦ ?_,
    by simp only [isB5_iff, hb5AsymErrataRel_iff]; decide⟩
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB5_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
    BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
  rintro ⟨⟨_, _, rfl, rfl, ⟨ha1, hb1, _⟩ | ⟨ha1, hb1, _⟩⟩,
    ⟨_, _, rfl, rfl, ⟨ha2, _, hc2⟩ | ⟨ha2, _, hc2⟩⟩⟩
  · exact False.elim (by cases hb1.symm.trans hc2)
  · exact False.elim (by cases ha1.symm.trans ha2)
  · exact False.elim (by cases ha1.symm.trans ha2)
  · exact False.elim (by cases hb1.symm.trans hc2)

/-- Direct correspondence between `BhFormula.axHB5Direct` and `IsB5` on all frames without
assuming `IsB2` or `IsB4`. -/
theorem validOnFrame_axHB5Direct_iff_isB5 {B : W → W → W → Prop}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    (∀ i j k l : Ω, (BhFormula.axHB5Direct i j k l : BhFormula P Ω).ValidOnFrame B) ↔ IsB5 B := by
  obtain ⟨f, hf⟩ := hΩ; rw [isB5_iff]
  refine ⟨fun hv x y z u hxyz hyuz ↦ ?_, fun h5 i j k l ↦ ?_⟩
  · obtain ⟨nV, hn0, hn1, hn2, hn3⟩ := exists_nomVal4 hf x y z u
    have hw := (BhFormula.validOnFrame_iff B _).mp (hv (f 0) (f 1) (f 2) (f 3)) (fun _ ↦ ∅) nV x
    rw [BhFormula.axHB5Direct_def] at hw
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom, hn0, hn1, hn2, hn3] at hw
    rcases hw ⟨⟨x, z, rfl, rfl, hxyz⟩, ⟨y, z, rfl, rfl, hyuz⟩⟩ with ⟨_, _, rfl, rfl, hxyu⟩
    exact hxyu
  · rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB5Direct_def]
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom]
    rintro ⟨⟨_, _, rfl, rfl, hb₁⟩, ⟨_, _, rfl, rfl, hb₂⟩⟩
    exact ⟨_, _, rfl, rfl, h5 _ _ _ _ hb₁ hb₂⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b5FrameClass` given four distinct nominals. -/
theorem isPureHybridAtDefinableOn_b5FrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    IsPureHybridAtDefinableOn (b5FrameClass.{w}) P Ω :=
  mkPureHybridAtDef4 BhFormula.axHB5Direct BhFormula.isPure_axHB5Direct fun _ ↦
    mem_b5FrameClass_iff.trans (validOnFrame_axHB5Direct_iff_isB5 hΩ).symm

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b5FrameClass` over an infinite nominal supply. -/
theorem isPureHybridAtDefinableOn_b5FrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (b5FrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_b5FrameClass_of_exists P (exists_fin4_injective_of_infinite Ω)

end CorrespondenceAndErrataHB5

/-! ### Correspondence and definability for `(HB6)`, `axHB6Full`, `(HB7)`, and `(HB8)` -/

section CorrespondencesB6ToB8

variable {P : Type v} {Ω : Type v'} {W : Type w}

/-- Fixed-nominal correspondence between `axHB6 i j k` and three-disjunct linearity `IsB6`. -/
theorem validOnFrame_axHB6_iff_isB6_of_pairwiseDistinct {B : W → W → W → Prop} {i j k : Ω}
    (hd : PairwiseDistinct i j k) :
    (BhFormula.axHB6 i j k : BhFormula P Ω).ValidOnFrame B ↔ IsB6 B := by
  refine ⟨fun hv ↦ ?_, fun h6 ↦ validOnFrame_axHB6_of_isB6 h6 i j k⟩
  rw [isB6_iff]; intro x y z hxyz
  obtain ⟨hxy, hxz, hyz⟩ := (pairwiseDistinct_iff x y z).mp hxyz
  obtain ⟨nV, hni, hnj, hnk⟩ := exists_nomVal3 hd x y z
  have hw := (BhFormula.validOnFrame_iff B _).mp hv (fun _ ↦ ∅) nV x
  rw [BhFormula.axHB6_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_or,
    BhFormula.satisfies_neg, BhFormula.satisfies_at, BhFormula.satisfies_bmod,
    BhFormula.satisfies_nom, hni, hnj, hnk] at hw
  rcases hw ⟨hxy, hxz, Ne.symm hyz⟩ with
    ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Schema correspondence between `(HB6)` and `IsB6` given three distinct nominals. -/
theorem validOnFrame_axHB6_iff_isB6 {B : W → W → W → Prop}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    (∀ i j k : Ω, (BhFormula.axHB6 i j k : BhFormula P Ω).ValidOnFrame B) ↔ IsB6 B := by
  obtain ⟨i₀, j₀, k₀, hd⟩ := hΩ
  exact ⟨fun h ↦ (validOnFrame_axHB6_iff_isB6_of_pairwiseDistinct hd).mp (h i₀ j₀ k₀),
    fun h6 i j k ↦ validOnFrame_axHB6_of_isB6 h6 i j k⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b6FrameClass` given three distinct nominals. -/
theorem isPureHybridAtDefinableOn_b6FrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    IsPureHybridAtDefinableOn (b6FrameClass.{w}) P Ω :=
  mkPureHybridAtDef3 BhFormula.axHB6 BhFormula.isPure_axHB6 fun _ ↦
    mem_b6FrameClass_iff.trans (validOnFrame_axHB6_iff_isB6 hΩ).symm

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b6FrameClass` over an infinite nominal supply. -/
theorem isPureHybridAtDefinableOn_b6FrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (b6FrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_b6FrameClass_of_exists P (exists_triple_of_infinite Ω)

private theorem validOnFrame_axHB6Full_of_isB6Full {B : W → W → W → Prop} (h6 : IsB6Full B)
    (i j k : Ω) : (BhFormula.axHB6Full i j k : BhFormula P Ω).ValidOnFrame B := by
  rw [BhFormula.validOnFrame_iff]; intro pV nV w; rw [BhFormula.axHB6Full_def]
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_or,
    BhFormula.satisfies_neg, BhFormula.satisfies_at, BhFormula.satisfies_bmod,
    BhFormula.satisfies_nom]
  rintro ⟨h1, h2, h3⟩
  rcases (isB6Full_iff B).mp h6 (nV i) (nV j) (nV k)
      ((pairwiseDistinct_iff _ _ _).mpr ⟨h1, h2, Ne.symm h3⟩) with h | h | h | h | h | h
  · exact Or.inl ⟨_, _, rfl, rfl, h⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, h⟩))))

/-- Fixed-nominal correspondence between `axHB6Full i j k` and six-disjunct linearity
`IsB6Full`. -/
theorem validOnFrame_axHB6Full_iff_isB6Full_of_pairwiseDistinct {B : W → W → W → Prop} {i j k : Ω}
    (hd : PairwiseDistinct i j k) :
    (BhFormula.axHB6Full i j k : BhFormula P Ω).ValidOnFrame B ↔ IsB6Full B := by
  refine ⟨fun hv ↦ ?_, fun h6 ↦ validOnFrame_axHB6Full_of_isB6Full h6 i j k⟩
  rw [isB6Full_iff]; intro x y z hxyz
  obtain ⟨hxy, hxz, hyz⟩ := (pairwiseDistinct_iff x y z).mp hxyz
  obtain ⟨nV, hni, hnj, hnk⟩ := exists_nomVal3 hd x y z
  have hw := (BhFormula.validOnFrame_iff B _).mp hv (fun _ ↦ ∅) nV x
  rw [BhFormula.axHB6Full_def] at hw
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_or,
    BhFormula.satisfies_neg, BhFormula.satisfies_at, BhFormula.satisfies_bmod,
    BhFormula.satisfies_nom, hni, hnj, hnk] at hw
  rcases hw ⟨hxy, hxz, Ne.symm hyz⟩ with ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩ |
    ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Schema correspondence between `axHB6Full` and `IsB6Full` given three distinct nominals. -/
theorem validOnFrame_axHB6Full_iff_isB6Full {B : W → W → W → Prop}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    (∀ i j k : Ω, (BhFormula.axHB6Full i j k : BhFormula P Ω).ValidOnFrame B) ↔ IsB6Full B := by
  obtain ⟨i₀, j₀, k₀, hd⟩ := hΩ
  exact ⟨fun h ↦ (validOnFrame_axHB6Full_iff_isB6Full_of_pairwiseDistinct hd).mp (h i₀ j₀ k₀),
    fun h6 i j k ↦ validOnFrame_axHB6Full_of_isB6Full h6 i j k⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b6FullFrameClass` given three distinct nominals. -/
theorem isPureHybridAtDefinableOn_b6FullFrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ i j k : Ω, PairwiseDistinct i j k) :
    IsPureHybridAtDefinableOn (b6FullFrameClass.{w}) P Ω :=
  mkPureHybridAtDef3 BhFormula.axHB6Full BhFormula.isPure_axHB6Full fun _ ↦
    mem_b6FullFrameClass_iff.trans (validOnFrame_axHB6Full_iff_isB6Full hΩ).symm

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b6FullFrameClass` over an infinite nominal
supply. -/
theorem isPureHybridAtDefinableOn_b6FullFrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (b6FullFrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_b6FullFrameClass_of_exists P (exists_triple_of_infinite Ω)

/-- Correspondence between the pure modal formula `axHB7` (`⟨B⟩(⊤, ⊤)`) and unboundedness
`IsB7`. -/
theorem validOnFrame_axHB7_iff_isB7 {B : W → W → W → Prop} :
    (BhFormula.axHB7 : BhFormula P Ω).ValidOnFrame B ↔ IsB7 B := by
  rw [isB7_iff]
  refine ⟨fun hv y ↦ ?_, fun h7 ↦ validOnFrame_axHB7_of_isB7 ((isB7_iff B).mpr h7)⟩
  have hw := (BhFormula.validOnFrame_iff B _).mp hv (fun _ ↦ ∅) (fun _ ↦ y) y
  rw [BhFormula.axHB7_def, BhFormula.satisfies_bmod] at hw
  rcases hw with ⟨x, z, _, _, hxyz⟩
  exact ⟨x, z, hxyz⟩

/-- Modal $\mathcal{L}_\beta$-definability of `b7FrameClass`. -/
theorem isModalDefinableOn_b7FrameClass (P : Type v) (Ω : Type v') :
    IsModalDefinableOn (b7FrameClass.{w}) P Ω := by
  rw [isModalDefinableOn_iff]
  refine ⟨{(BhFormula.axHB7 : BhFormula P Ω).toPoly}, ?_, fun F ↦ ?_⟩
  · rintro _ rfl; rw [BhFormula.axHB7_def]; simp
  · rw [mem_b7FrameClass_iff, ← validOnFrame_axHB7_iff_isB7 (P := P) (Ω := Ω),
      ← validOnFrame_toPoly_iff_toBetweenness F, validOnFrameSet_iff]
    simp

/-- Pure $\mathcal{H}_\beta(@)$-definability of `b7FrameClass`. -/
theorem isPureHybridAtDefinableOn_b7FrameClass (P : Type v) (Ω : Type v') :
    IsPureHybridAtDefinableOn (b7FrameClass.{w}) P Ω := by
  refine ⟨{(BhFormula.axHB7 : BhFormula P Ω).toPoly}, ?_, fun F ↦ ?_⟩
  · rintro _ rfl; exact toPoly_isPureHybridAt_of_isPure BhFormula.isPure_axHB7
  · rw [mem_b7FrameClass_iff, ← validOnFrame_axHB7_iff_isB7 (P := P) (Ω := Ω),
      ← validOnFrame_toPoly_iff_toBetweenness F, validOnFrameSet_iff]
    simp

/-- Every dense frame (`IsB8`) validates `polyHB8 i j`. -/
theorem validOnFrame_polyHB8_of_isB8 {F : Frame.{0, w} betaType} (h8 : IsB8 F.toBetweenness)
    (i j : Ω) : ValidOnFrame F (polyHB8 i j : PolyFormula betaType P Ω) := by
  rw [validOnFrame_iff]; intro V w
  rw [polyHB8_def, PolyFormula.satisfies_imp, PolyFormula.satisfies_neg,
    PolyFormula.satisfies_at, PolyFormula.satisfies_nom, PolyFormula.satisfies_ex]
  intro hij
  obtain ⟨u, hu⟩ := (isB8_iff _).mp h8 (V.nomVal i) (V.nomVal j) hij
  exact ⟨u, PolyFormula.satisfies_bmod.mpr ⟨V.nomVal i, V.nomVal j,
    (rel_ite_iff_toBetweenness F _ u _).mpr hu,
    PolyFormula.satisfies_nom.mpr rfl, PolyFormula.satisfies_nom.mpr rfl⟩⟩

/-- Fixed-nominal correspondence between `polyHB8 i j` (`i ≠ j`) and density `IsB8`. -/
theorem validOnFrame_polyHB8_iff_isB8_of_ne {F : Frame.{0, w} betaType} {i j : Ω} (hij : i ≠ j) :
    ValidOnFrame F (polyHB8 i j : PolyFormula betaType P Ω) ↔ IsB8 F.toBetweenness := by
  classical
  refine ⟨fun hv ↦ ?_, fun h8 ↦ validOnFrame_polyHB8_of_isB8 h8 i j⟩
  rw [isB8_iff]; intro x z hxz
  let V : Valuation F P Ω := ⟨fun _ ↦ ∅, fun m ↦ if m = i then x else z⟩
  have hVi : V.nomVal i = x := by simp [V]
  have hVj : V.nomVal j = z := by simp [V, hij.symm]
  have hw := validOnFrame_iff.mp hv V x
  rw [polyHB8_def, PolyFormula.satisfies_imp, PolyFormula.satisfies_neg,
    PolyFormula.satisfies_at, PolyFormula.satisfies_nom, PolyFormula.satisfies_ex,
    hVi, hVj] at hw
  obtain ⟨u, hu⟩ := hw hxz
  rcases PolyFormula.satisfies_bmod.mp hu with ⟨a, b, hrel, ha, hb⟩
  simp only [PolyFormula.satisfies_nom, hVi, hVj] at ha hb
  rw [ha, hb] at hrel
  exact ⟨u, (rel_ite_iff_toBetweenness F x u z).mp hrel⟩

/-- Schema correspondence between `(HB8)` and `IsB8` over a nontrivial nominal supply. -/
theorem validOnFrame_polyHB8_iff_isB8 [Nontrivial Ω] {F : Frame.{0, w} betaType} :
    (∀ i j : Ω, ValidOnFrame F (polyHB8 i j : PolyFormula betaType P Ω)) ↔
      IsB8 F.toBetweenness := by
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne Ω
  exact ⟨fun h ↦ (validOnFrame_polyHB8_iff_isB8_of_ne hij).mp (h i₀ j₀),
    fun h8 i j ↦ validOnFrame_polyHB8_of_isB8 h8 i j⟩

/-- Pure $\mathcal{H}_\beta(@, \mathsf{E})$-definability of `b8FrameClass` over a nontrivial nominal
supply. -/
theorem isPureHybridAtExDefinableOn_b8FrameClass (P : Type v) (Ω : Type v') [Nontrivial Ω] :
    IsPureHybridAtExDefinableOn (b8FrameClass.{w}) P Ω := by
  rw [isPureHybridAtExDefinableOn_iff]
  refine ⟨{φ | ∃ i j : Ω, φ = (polyHB8 i j : PolyFormula betaType P Ω)}, ?_, fun F ↦ ?_⟩
  · rintro _ ⟨i, j, rfl⟩; exact isPure_polyHB8 i j
  · rw [mem_b8FrameClass_iff, ← validOnFrame_polyHB8_iff_isB8 (P := P) (Ω := Ω),
      validOnFrameSet_iff]
    refine ⟨fun h φ hφ ↦ ?_, fun h i j ↦ h (polyHB8 i j) ⟨i, j, rfl⟩⟩
    rcases hφ with ⟨i, j, rfl⟩
    exact h i j

end CorrespondencesB6ToB8

/-! ### Definability of `LBWE` and `DLBWE`, and abstract relative density -/

section LbweAndDlbweDefinability

variable {P : Type v} {Ω : Type v'}

/-- The pure $\mathcal{H}_\beta(@)$ axiom set `(HB1)`--`(HB7)` defining `lbweFrameClass`. -/
def lbweHybridAtAxioms (P : Type v) (Ω : Type v') : Set (PolyFormula betaType P Ω) :=
  {φ | (∃ i j k : Ω, φ = (BhFormula.axHB1 i j k).toPoly) ∨
       (∃ i j : Ω, φ = (BhFormula.axHB2 i j).toPoly) ∨
       (∃ i j k : Ω, φ = (BhFormula.axHB3 i j k).toPoly) ∨
       (∃ i j k l : Ω, φ = (BhFormula.axHB4 i j k l).toPoly) ∨
       (∃ i j k l : Ω, φ = (BhFormula.axHB5 i j k l).toPoly) ∨
       (∃ i j k : Ω, φ = (BhFormula.axHB6 i j k).toPoly) ∨
       φ = (BhFormula.axHB7 : BhFormula P Ω).toPoly}

theorem lbweHybridAtAxioms_def (P : Type v) (Ω : Type v') :
    lbweHybridAtAxioms P Ω =
      {φ | (∃ i j k : Ω, φ = (BhFormula.axHB1 i j k).toPoly) ∨
           (∃ i j : Ω, φ = (BhFormula.axHB2 i j).toPoly) ∨
           (∃ i j k : Ω, φ = (BhFormula.axHB3 i j k).toPoly) ∨
           (∃ i j k l : Ω, φ = (BhFormula.axHB4 i j k l).toPoly) ∨
           (∃ i j k l : Ω, φ = (BhFormula.axHB5 i j k l).toPoly) ∨
           (∃ i j k : Ω, φ = (BhFormula.axHB6 i j k).toPoly) ∨
           φ = (BhFormula.axHB7 : BhFormula P Ω).toPoly} := by rfl

private theorem isPureHybridAt_of_mem_lbweHybridAtAxioms {φ : PolyFormula betaType P Ω}
    (hφ : φ ∈ lbweHybridAtAxioms P Ω) : φ.IsPureHybridAt := by
  rcases hφ with ⟨i, j, k, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩ | ⟨i, j, k, l, rfl⟩ |
    ⟨i, j, k, l, rfl⟩ | ⟨i, j, k, rfl⟩ | rfl
  · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB1 i j k)
  · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB2 i j)
  · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB3 i j k)
  · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB4 i j k l)
  · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB5 i j k l)
  · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB6 i j k)
  · exact toPoly_isPureHybridAt_of_isPure BhFormula.isPure_axHB7

/-- Frame correspondence between `lbweHybridAtAxioms` and `lbweFrameClass` over four distinct
nominals. -/
theorem validOnFrameSet_lbweHybridAtAxioms_iff (F : Frame.{0, w} betaType)
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    ValidOnFrameSet F (lbweHybridAtAxioms P Ω) ↔ F ∈ lbweFrameClass := by
  have h3 := exists_triple_of_fin4 hΩ
  obtain ⟨f, hf⟩ := hΩ
  have _ : Nontrivial Ω := ⟨⟨f 0, f 1, hf.ne (by decide)⟩⟩
  rw [mem_lbweFrameClass_iff, validOnFrameSet_iff]
  refine ⟨fun hv ↦ ?_, fun hL φ hφ ↦ ?_⟩
  · have h1 : IsB1 F.toBetweenness := (validOnFrame_axHB1_iff_isB1 (P := P) h3).mp fun i j k ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp
        (hv (BhFormula.axHB1 i j k).toPoly (Or.inl ⟨i, j, k, rfl⟩))
    have h2 : IsB2 F.toBetweenness := (validOnFrame_axHB2_iff_isB2 (P := P) (Ω := Ω)).mp fun i j ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp
        (hv (BhFormula.axHB2 i j).toPoly (Or.inr (Or.inl ⟨i, j, rfl⟩)))
    have h3' : IsB3 F.toBetweenness := (validOnFrame_axHB3_iff_isB3 (P := P) h3).mp fun i j k ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp
        (hv (BhFormula.axHB3 i j k).toPoly (Or.inr (Or.inr (Or.inl ⟨i, j, k, rfl⟩))))
    have h4 : IsB4 F.toBetweenness :=
      (validOnFrame_axHB4_iff_isB4_of_isB2 (P := P) ⟨f, hf⟩ h2).mp fun i j k l ↦
        (validOnFrame_toPoly_iff_toBetweenness F _).mp
          (hv (BhFormula.axHB4 i j k l).toPoly
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, rfl⟩)))))
    have h5 : IsB5 F.toBetweenness :=
      (validOnFrame_axHB5_iff_isB5_of_isB2_isB4 (P := P) ⟨f, hf⟩ h2 h4).mp fun i j k l ↦
        (validOnFrame_toPoly_iff_toBetweenness F _).mp
          (hv (BhFormula.axHB5 i j k l).toPoly
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, rfl⟩))))))
    have h6 : IsB6 F.toBetweenness := (validOnFrame_axHB6_iff_isB6 (P := P) h3).mp fun i j k ↦
      (validOnFrame_toPoly_iff_toBetweenness F _).mp
        (hv (BhFormula.axHB6 i j k).toPoly
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, rfl⟩)))))))
    have h7 : IsB7 F.toBetweenness := (validOnFrame_axHB7_iff_isB7 (P := P) (Ω := Ω)).mp
      ((validOnFrame_toPoly_iff_toBetweenness F _).mp
        (hv (BhFormula.axHB7 : BhFormula P Ω).toPoly
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    exact ⟨h1, h2, h3', h4, h5, h6, h7⟩
  · rcases hφ with ⟨i, j, k, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩ | ⟨i, j, k, l, rfl⟩ |
      ⟨i, j, k, l, rfl⟩ | ⟨i, j, k, rfl⟩ | rfl
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (validOnFrame_axHB1_of_isB1 hL.b1 i j k)
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (validOnFrame_axHB2_of_isB2 hL.b2 i j)
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (validOnFrame_axHB3_of_isB3 hL.b3 i j k)
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (hL.validOnFrame_axHB4 i j k l)
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (hL.validOnFrame_axHB5 i j k l)
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (validOnFrame_axHB6_of_isB6 hL.b6 i j k)
    · exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (validOnFrame_axHB7_of_isB7 hL.b7)

/-- Pure $\mathcal{H}_\beta(@)$-definability of `lbweFrameClass` given four distinct nominals. -/
theorem isPureHybridAtDefinableOn_lbweFrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    IsPureHybridAtDefinableOn (lbweFrameClass.{w}) P Ω :=
  ⟨lbweHybridAtAxioms P Ω, fun _ hφ ↦ isPureHybridAt_of_mem_lbweHybridAtAxioms hφ,
    fun F ↦ (validOnFrameSet_lbweHybridAtAxioms_iff F hΩ).symm⟩

/-- $\mathcal{H}_\beta(@)$-definability of `lbweFrameClass` given four distinct nominals. -/
theorem isHybridAtDefinableOn_lbweFrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    IsHybridAtDefinableOn (lbweFrameClass.{w}) P Ω :=
  (isPureHybridAtDefinableOn_lbweFrameClass_of_exists P hΩ).isHybridAtDefinableOn

/-- Pure $\mathcal{H}_\beta(@)$-definability of `lbweFrameClass` over an infinite nominal supply. -/
theorem isPureHybridAtDefinableOn_lbweFrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (lbweFrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_lbweFrameClass_of_exists P (exists_fin4_injective_of_infinite Ω)

/-- $\mathcal{H}_\beta(@)$-definability of `lbweFrameClass` over an infinite nominal supply. -/
theorem isHybridAtDefinableOn_lbweFrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsHybridAtDefinableOn (lbweFrameClass.{w}) P Ω :=
  (isPureHybridAtDefinableOn_lbweFrameClass P Ω).isHybridAtDefinableOn

/-- Whenever `lbweFrameClass` is $\mathcal{H}_\beta(@)$-definable, `dlbweFrameClass` is
$\mathcal{H}_\beta(@)$-definable iff `b8FrameClass` is relatively $\mathcal{H}_\beta(@)$-definable
with respect to `lbweFrameClass`, proved via union of defining formula sets. -/
theorem isHybridAtDefinableOn_dlbweFrameClass_iff_of_lbweDefinable
    (hLBWE : IsHybridAtDefinableOn (lbweFrameClass.{w}) P Ω) :
    IsHybridAtDefinableOn (dlbweFrameClass.{w}) P Ω ↔
      IsRelativelyHybridAtDefinableOn (b8FrameClass.{w}) (lbweFrameClass.{w}) P Ω := by
  rw [isHybridAtDefinableOn_iff, isRelativelyHybridAtDefinableOn_iff]
  refine ⟨fun ⟨Φ, hΦ, hDL⟩ ↦ ⟨Φ, hΦ, fun F hFL ↦ ?_⟩, fun ⟨Φ₈, hΦ₈, hRel⟩ ↦ ?_⟩
  · rw [mem_b8FrameClass_iff, ← hDL F, mem_dlbweFrameClass_iff, isDLBWE_iff]
    exact (and_iff_right (mem_lbweFrameClass_iff.mp hFL)).symm
  · obtain ⟨ΦL, hΦL, hDefL⟩ := isHybridAtDefinableOn_iff.mp hLBWE
    refine ⟨ΦL ∪ Φ₈, fun φ hφ ↦ hφ.elim (hΦL φ) (hΦ₈ φ), fun F ↦ ?_⟩
    rw [mem_dlbweFrameClass_iff, isDLBWE_iff, ← mem_lbweFrameClass_iff, ← mem_b8FrameClass_iff]
    have hUnion : ValidOnFrameSet F (ΦL ∪ Φ₈) ↔ ValidOnFrameSet F ΦL ∧ ValidOnFrameSet F Φ₈ := by
      simp only [validOnFrameSet_iff, Set.mem_union]
      exact ⟨fun h ↦ ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩,
        fun ⟨h1, h2⟩ φ hφ ↦ hφ.elim (h1 φ) (h2 φ)⟩
    rw [hUnion, ← hDefL F]
    exact ⟨fun ⟨hFL, hB8⟩ ↦ ⟨hFL, (hRel F hFL).mp hB8⟩,
      fun ⟨hFL, hv⟩ ↦ ⟨hFL, (hRel F hFL).mpr hv⟩⟩

/-- Given four distinct nominals in `Ω`, `dlbweFrameClass` is $\mathcal{H}_\beta(@)$-definable iff
`b8FrameClass` is relatively $\mathcal{H}_\beta(@)$-definable with respect to `lbweFrameClass`. -/
theorem isHybridAtDefinableOn_dlbweFrameClass_iff_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    IsHybridAtDefinableOn (dlbweFrameClass.{w}) P Ω ↔
      IsRelativelyHybridAtDefinableOn (b8FrameClass.{w}) (lbweFrameClass.{w}) P Ω :=
  isHybridAtDefinableOn_dlbweFrameClass_iff_of_lbweDefinable
    (isHybridAtDefinableOn_lbweFrameClass_of_exists P hΩ)

/-- Over an infinite nominal supply, `dlbweFrameClass` is $\mathcal{H}_\beta(@)$-definable iff
`b8FrameClass` is relatively $\mathcal{H}_\beta(@)$-definable with respect to `lbweFrameClass`. -/
theorem isHybridAtDefinableOn_dlbweFrameClass_iff (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsHybridAtDefinableOn (dlbweFrameClass.{w}) P Ω ↔
      IsRelativelyHybridAtDefinableOn (b8FrameClass.{w}) (lbweFrameClass.{w}) P Ω :=
  isHybridAtDefinableOn_dlbweFrameClass_iff_of_lbweDefinable
    (isHybridAtDefinableOn_lbweFrameClass P Ω)

private theorem isB8_of_isLBWE_of_validOnFrame_axHB8'_of_ne {W : Type w} {B : W → W → W → Prop}
    (hLBWE : IsLBWE B) {i j : Ω} (hij : i ≠ j)
    (h8 : (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B) : IsB8 B := by
  classical
  rw [isB8_iff]; intro x z hxz; by_contra hno
  obtain ⟨t, hxzt⟩ := hLBWE.exists_to_one_side_right hxz.symm
  let nV : Ω → W := fun m ↦ if m = i then x else t
  have hv := (BhFormula.validOnFrame_iff B _).mp h8 (fun _ ↦ ∅) nV z
  rw [BhFormula.axHB8'_def] at hv
  simp only [BhFormula.satisfies_imp, BhFormula.satisfies_conv, BhFormula.satisfies_bmod,
    BhFormula.satisfies_or, BhFormula.satisfies_nom, show nV i = x by simp [nV],
    show nV j = t by simp [nV, hij.symm]] at hv
  obtain ⟨u, v, hu_conv, hv_conv, huzv⟩ := hv ⟨x, t, rfl, rfl, hxzt⟩
  have hconv : ∀ {s : W},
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
  rcases hLBWE.proj_right (hside (hconv hu_conv) huz) (hside (hconv hv_conv) hvz.symm) with
    rfl | hzvu | hzuv
  · exact huv rfl
  · exact hLBWE.asym huzv (hLBWE.symm hzvu)
  · exact hLBWE.asym (hLBWE.symm huzv) (hLBWE.symm hzuv)

/-- Pure $\mathcal{H}_\beta(@)$-definability of `dlbweFrameClass` given four distinct nominals,
witnessed by `(HB1)`--`(HB7)` together with `(HB8')`. -/
theorem isPureHybridAtDefinableOn_dlbweFrameClass_of_exists (P : Type v) {Ω : Type v'}
    (hΩ : ∃ f : Fin 4 → Ω, Function.Injective f) :
    IsPureHybridAtDefinableOn (dlbweFrameClass.{w}) P Ω := by
  refine ⟨lbweHybridAtAxioms P Ω ∪ {φ | ∃ i j : Ω, φ = (BhFormula.axHB8' i j).toPoly},
    ?_, fun F ↦ ?_⟩
  · rintro φ (hL | ⟨i, j, rfl⟩)
    · exact isPureHybridAt_of_mem_lbweHybridAtAxioms hL
    · exact toPoly_isPureHybridAt_of_isPure (BhFormula.isPure_axHB8' i j)
  · obtain ⟨f, hf⟩ := hΩ
    rw [mem_dlbweFrameClass_iff, isDLBWE_iff, ← mem_lbweFrameClass_iff,
      ← validOnFrameSet_lbweHybridAtAxioms_iff (P := P) F ⟨f, hf⟩]
    simp only [validOnFrameSet_iff]
    refine ⟨fun ⟨hvL, hB8⟩ φ hφ ↦ ?_, fun hv ↦ ?_⟩
    · rcases hφ with hL | ⟨i, j, rfl⟩
      · exact hvL φ hL
      · have hDL : IsDLBWE F.toBetweenness :=
          ⟨mem_lbweFrameClass_iff.mp ((validOnFrameSet_lbweHybridAtAxioms_iff F ⟨f, hf⟩).mp
            (validOnFrameSet_iff.mpr hvL)), hB8⟩
        exact (validOnFrame_toPoly_iff_toBetweenness F _).mpr (hDL.validOnFrame_axHB8' i j)
    · have hvL : ∀ φ ∈ lbweHybridAtAxioms P Ω, ValidOnFrame F φ :=
        fun φ hφ ↦ hv φ (Or.inl hφ)
      have hFL : IsLBWE F.toBetweenness :=
        mem_lbweFrameClass_iff.mp ((validOnFrameSet_lbweHybridAtAxioms_iff F ⟨f, hf⟩).mp
          (validOnFrameSet_iff.mpr hvL))
      have h8 := (validOnFrame_toPoly_iff_toBetweenness F (BhFormula.axHB8' (f 0) (f 1))).mp
        (hv (BhFormula.axHB8' (f 0) (f 1)).toPoly (Or.inr ⟨f 0, f 1, rfl⟩))
      exact ⟨hvL, isB8_of_isLBWE_of_validOnFrame_axHB8'_of_ne hFL (hf.ne (by decide)) h8⟩

/-- Pure $\mathcal{H}_\beta(@)$-definability of `dlbweFrameClass` over an infinite nominal
supply. -/
theorem isPureHybridAtDefinableOn_dlbweFrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsPureHybridAtDefinableOn (dlbweFrameClass.{w}) P Ω :=
  isPureHybridAtDefinableOn_dlbweFrameClass_of_exists P (exists_fin4_injective_of_infinite Ω)

/-- $\mathcal{H}_\beta(@)$-definability of `dlbweFrameClass` over an infinite nominal supply. -/
theorem isHybridAtDefinableOn_dlbweFrameClass (P : Type v) (Ω : Type v') [Infinite Ω] :
    IsHybridAtDefinableOn (dlbweFrameClass.{w}) P Ω :=
  (isPureHybridAtDefinableOn_dlbweFrameClass P Ω).isHybridAtDefinableOn

end LbweAndDlbweDefinability

end Papers.arxiv_2410_20837

end
