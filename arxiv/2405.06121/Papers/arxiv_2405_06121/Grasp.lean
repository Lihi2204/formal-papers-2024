module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Papers.arxiv_2405_06121.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_06121.GaspPrecomp

/-!
# $\mathsf{GRASP}$ Codes, $(4, L, 4)$ Construction & Converse, and Admissible Tables

Formalization of Section 5 (`def:GRASP`, Eq. `(12)`, `thm:grasp4L4`, `Figure 4` /
`tab:GRASP_examples2`, `thm:4L4Npre`) and Section 6 (`gap`, admissible tables) of
`arXiv:2405.06121v3`, verified under standard Lean axioms.
-/

public section
open scoped Pointwise
namespace Papers.arxiv_2405_06121

private lemma Icc_add_Icc_int {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Finset.Icc a b + Finset.Icc c d = Finset.Icc (a + c) (b + d) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hac, hbd⟩
    by_cases hz : z - c ≤ b
    · exact ⟨z - c, ⟨by omega, hz⟩, c, ⟨le_rfl, hcd⟩, by ring⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by ring⟩

private lemma card_add_ge_of_nonempty {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  have hdisj : Disjoint (A.image (· + B.min' hB))
      ((B.erase (B.min' hB)).image (A.max' hA + ·)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, hb, hEq⟩
    have hb_ne : b ≠ B.min' hB := (Finset.mem_erase.mp hb).1
    have hb_lt : B.min' hB < b := lt_of_le_of_ne (Finset.min'_le B b (Finset.mem_erase.mp hb).2)
      hb_ne.symm
    have ha_le : a ≤ A.max' hA := Finset.le_max' A a ha
    linarith
  have hsub : A.image (· + B.min' hB) ∪ (B.erase (B.min' hB)).image (A.max' hA + ·) ⊆ A + B := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.add_mem_add ha (Finset.min'_mem B hB)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact Finset.add_mem_add (Finset.max'_mem A hA) (Finset.mem_erase.mp hb).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective _),
    Finset.card_image_of_injective _ (add_right_injective _),
    Finset.card_erase_of_mem (Finset.min'_mem B hB)] at hcard
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  omega

/-! ### Gap Sequences, Ordered Finset Maps, and Difference-Disjoint Sets -/

/-- Gap sequence `\gap(t; p, r)` indexed by `Fin t`: `j ↦ p * ⌊j / r⌋ + (j % r)`. -/
def gapSeq (t p r : ℕ) : Fin t → ℤ :=
  fun j ↦ (p : ℤ) * ((j.1 / r : ℕ) : ℤ) + ((j.1 % r : ℕ) : ℤ)
theorem gapSeq_def (t p r : ℕ) : gapSeq t p r =
    fun j ↦ (p : ℤ) * ((j.1 / r : ℕ) : ℤ) + ((j.1 % r : ℕ) : ℤ) := by unfold gapSeq; rfl
@[simp] theorem gapSeq_apply (t p r : ℕ) (j : Fin t) : gapSeq t p r j =
    (p : ℤ) * ((j.1 / r : ℕ) : ℤ) + ((j.1 % r : ℕ) : ℤ) := by unfold gapSeq; rfl

/-- Gap set `\gap(t; p, r) = {p * ⌊j / r⌋ + (j % r) | 0 ≤ j < t}`. -/
def gapSet (t p r : ℕ) : Finset ℤ := Finset.univ.image (gapSeq t p r)
theorem gapSet_def (t p r : ℕ) :
    gapSet t p r = Finset.univ.image (gapSeq t p r) := by unfold gapSet; rfl
@[simp] theorem mem_gapSet_iff {t p r : ℕ} {z : ℤ} : z ∈ gapSet t p r ↔
    ∃ j : Fin t, (p : ℤ) * ((j.1 / r : ℕ) : ℤ) + ((j.1 % r : ℕ) : ℤ) = z := by
  simp [gapSet_def, gapSeq_apply]
theorem mem_gapSet_iff_exists {t p r : ℕ} {z : ℤ} :
    z ∈ gapSet t p r ↔ ∃ j : Fin t, gapSeq t p r j = z := by simp [gapSet_def]
theorem gapSeq_nonneg (t p r : ℕ) (j : Fin t) : 0 ≤ gapSeq t p r j := by
  rw [gapSeq_apply]; positivity
theorem gaspAlphaR_eq_add_gapSeq (K L T r : ℕ) (t : Fin T) :
    gaspAlphaR K L T r t = (K * L : ℤ) + gapSeq T K r t := by
  simp only [gaspAlphaR_apply, gapSeq_apply]; ring

private lemma euclid_pair_inj {a k₁ k₂ ℓ₁ ℓ₂ : ℕ} (h1 : k₁ < a) (h2 : k₂ < a)
    (h : (k₁ : ℤ) + (a : ℤ) * ℓ₁ = (k₂ : ℤ) + (a : ℤ) * ℓ₂) : k₁ = k₂ ∧ ℓ₁ = ℓ₂ := by
  have hN : k₁ + a * ℓ₁ = k₂ + a * ℓ₂ := by exact_mod_cast h
  have hℓ : ℓ₁ = ℓ₂ := by
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | heq | hgt
    · have := Nat.mul_le_mul_left a (by omega : ℓ₁ + 1 ≤ ℓ₂); nlinarith
    · exact heq
    · have := Nat.mul_le_mul_left a (by omega : ℓ₂ + 1 ≤ ℓ₁); nlinarith
  exact ⟨by nlinarith, hℓ⟩

/-- For `1 ≤ r ≤ p`, `gapSeq t p r` is injective. -/
theorem gapSeq_injective {t p r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    Function.Injective (gapSeq t p r) := by
  intro j₁ j₂ hEq; simp only [gapSeq_apply] at hEq
  rcases euclid_pair_inj (lt_of_lt_of_le (Nat.mod_lt j₁.1 (by omega)) hrp)
    (lt_of_lt_of_le (Nat.mod_lt j₂.1 (by omega)) hrp) (by linarith : ((j₁.1 % r : ℕ) : ℤ) +
      (p : ℤ) * (j₁.1 / r : ℕ) = ((j₂.1 % r : ℕ) : ℤ) + (p : ℤ) * (j₂.1 / r : ℕ)) with ⟨_, hd⟩
  have ha := Nat.div_add_mod j₁.1 r; have hb := Nat.div_add_mod j₂.1 r; ext; rw [hd] at ha; omega

/-- Canonical increasing map from `Fin n` onto a `Finset ℤ` of cardinality `n`. -/
def finsetMap {n : ℕ} {S : Finset ℤ} (hS : S.card = n) : Fin n → ℤ :=
  fun i ↦ S.orderEmbOfFin hS i
theorem finsetMap_def {n : ℕ} {S : Finset ℤ} (hS : S.card = n) :
    finsetMap hS = fun i ↦ S.orderEmbOfFin hS i := by unfold finsetMap; rfl
theorem finsetMap_injective {n : ℕ} {S : Finset ℤ} (hS : S.card = n) :
    Function.Injective (finsetMap hS) := by
  rw [finsetMap_def]; exact (S.orderEmbOfFin hS).injective
theorem finsetMap_mem {n : ℕ} {S : Finset ℤ} (hS : S.card = n) (i : Fin n) :
    finsetMap hS i ∈ S := by rw [finsetMap_def]; exact S.orderEmbOfFin_mem hS i
theorem image_finsetMap {n : ℕ} {S : Finset ℤ} (hS : S.card = n) :
    Finset.univ.image (finsetMap hS) = S := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, finsetMap_def]
  change z ∈ Set.range (S.orderEmbOfFin hS) ↔ z ∈ S; rw [S.range_orderEmbOfFin hS, Finset.mem_coe]

/-- Two integer sets `P, Q` are difference-disjoint when `(P - P) ∩ (Q - Q) = {0}`. -/
def diffDisjoint (P Q : Finset ℤ) : Prop := (P - P) ∩ (Q - Q) = {0}
theorem diffDisjoint_def (P Q : Finset ℤ) :
    diffDisjoint P Q = ((P - P) ∩ (Q - Q) = {0}) := by unfold diffDisjoint; rfl
@[simp] theorem diffDisjoint_iff (P Q : Finset ℤ) :
    diffDisjoint P Q ↔ (P - P) ∩ (Q - Q) = {0} := by unfold diffDisjoint; exact Iff.rfl

private lemma add_eq_image_product (P Q : Finset ℤ) :
    P + Q = (P ×ˢ Q).image (fun x : ℤ × ℤ ↦ x.1 + x.2) := by
  ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ ↦ ⟨(p, q), ⟨hp, hq⟩, h⟩,
    fun ⟨⟨p, q⟩, ⟨hp, hq⟩, h⟩ ↦ ⟨p, hp, q, hq, h⟩⟩
private lemma injOn_add_of_card_eq {P Q : Finset ℤ} {K L : ℕ}
    (hP : P.card = K) (hQ : Q.card = L) (hPQ : (P + Q).card = K * L) :
    Set.InjOn (fun x : ℤ × ℤ ↦ x.1 + x.2) (↑(P ×ˢ Q)) := by
  rw [← Finset.card_image_iff, ← add_eq_image_product, Finset.card_product, hP, hQ, hPQ]
private lemma redBlock_inj_of_card_add_eq {K L : ℕ} {P Q : Finset ℤ}
    (hP : P.card = K) (hQ : Q.card = L) (hPQ : (P + Q).card = K * L) :
    Function.Injective (fun x : Fin K × Fin L ↦ finsetMap hP x.1 + finsetMap hQ x.2) := by
  have hinj := injOn_add_of_card_eq hP hQ hPQ; intro ⟨k₁, ℓ₁⟩ ⟨k₂, ℓ₂⟩ hEq
  have hp := hinj
    (show (finsetMap hP k₁, finsetMap hQ ℓ₁) ∈ ↑(P ×ˢ Q) from by simp [finsetMap_mem])
    (show (finsetMap hP k₂, finsetMap hQ ℓ₂) ∈ ↑(P ×ˢ Q) from by simp [finsetMap_mem]) hEq
  exact Prod.ext (finsetMap_injective hP (Prod.mk.inj hp).1)
    (finsetMap_injective hQ (Prod.mk.inj hp).2)

/-- Nonempty `P, Q : Finset ℤ` satisfy `(P - P) ∩ (Q - Q) = {0}` iff `+` is injective on
`P ×ˢ Q`. -/
theorem diffDisjoint_iff_injOn_add {P Q : Finset ℤ} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    diffDisjoint P Q ↔ Set.InjOn (fun x : ℤ × ℤ ↦ x.1 + x.2) (↑(P ×ˢ Q)) := by
  rcases hP with ⟨p₀, hp₀⟩; rcases hQ with ⟨q₀, hq₀⟩; rw [diffDisjoint_iff]; constructor
  · intro hdiff ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ hadd
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hmem : p₁ - p₂ ∈ (P - P) ∩ (Q - Q) := Finset.mem_inter.mpr ⟨Finset.mem_sub.mpr
      ⟨p₁, h₁.1, p₂, h₂.1, rfl⟩, (by dsimp only at hadd; omega : p₁ - p₂ = q₂ - q₁) ▸
        Finset.mem_sub.mpr ⟨q₂, h₂.2, q₁, h₁.2, rfl⟩⟩
    rw [hdiff, Finset.mem_singleton] at hmem
    exact Prod.ext (by omega) (by dsimp only at hadd; omega)
  · intro hinj; ext z; simp only [Finset.mem_inter, Finset.mem_sub, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨p₀, hp₀, p₀, hp₀, sub_self p₀⟩, ⟨q₀, hq₀, q₀, hq₀, sub_self q₀⟩⟩⟩
    rintro ⟨⟨p₁, hp₁, p₂, hp₂, _⟩, ⟨q₂, hq₂, q₁, hq₁, _⟩⟩
    have hp := hinj
      (show (p₁, q₁) ∈ ↑(P ×ˢ Q) from Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp₁, hq₁⟩))
      (show (p₂, q₂) ∈ ↑(P ×ˢ Q) from Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp₂, hq₂⟩))
      (by dsimp only; omega)
    have := (Prod.mk.inj hp).1; omega

/-- Nonempty `P, Q : Finset ℤ` are difference-disjoint iff `|P + Q| = |P| * |Q|`. -/
theorem diffDisjoint_iff_card_add_eq {P Q : Finset ℤ} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    diffDisjoint P Q ↔ (P + Q).card = P.card * Q.card := by
  rw [diffDisjoint_iff_injOn_add hP hQ, add_eq_image_product, ← Finset.card_product,
    Finset.card_image_iff]

private lemma redBlockSet_eq {K L : ℕ} (αI : Fin K → ℤ) (βI : Fin L → ℤ) :
    redBlockSet αI βI = Finset.univ.image αI + Finset.univ.image βI := by
      ext z; simp [Finset.mem_add]
private lemma blueBlockSet_eq {K T : ℕ} (αI : Fin K → ℤ) (βR : Fin T → ℤ) :
    blueBlockSet αI βR = Finset.univ.image αI + Finset.univ.image βR := by
      ext z; simp [Finset.mem_add]
private lemma greenBlockSet_eq {L T : ℕ} (αR : Fin T → ℤ) (βI : Fin L → ℤ) :
    greenBlockSet αR βI = Finset.univ.image αR + Finset.univ.image βI := by
  ext z; simp [Finset.mem_add]
private lemma zero_add_finset (I : Finset ℤ) : ({0} : Finset ℤ) + I = I := by
  ext z; simp [Finset.mem_add]
private lemma add_shift_eq_image (S I : Finset ℤ) (c : ℤ) :
    S + ({c} + I) = (S + I).image (c + ·) := by
  ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨s, hs, _, ⟨_, rfl, t, ht, h1⟩, h2⟩ ↦ ⟨s + t, ⟨s, hs, t, ht, rfl⟩, by linarith⟩,
    fun ⟨_, ⟨s, hs, t, ht, rfl⟩, h⟩ ↦ ⟨s, hs, c + t, ⟨c, rfl, t, ht, rfl⟩, by linarith⟩⟩

/-! ### Section 5 (`def:GRASP` Part 1): Common-Interval $\mathsf{GRASP}$ -/

/-- Random exponent sequence `t ↦ c + t` for common-interval $\mathsf{GRASP}$. -/
def graspCommonBetaR (T : ℕ) (c : ℤ) : Fin T → ℤ := fun t ↦ c + (t.1 : ℤ)
theorem graspCommonBetaR_def (T : ℕ) (c : ℤ) :
    graspCommonBetaR T c = fun t ↦ c + (t.1 : ℤ) := by unfold graspCommonBetaR; rfl
@[simp] theorem graspCommonBetaR_apply (T : ℕ) (c : ℤ) (t : Fin T) :
    graspCommonBetaR T c t = c + (t.1 : ℤ) := by unfold graspCommonBetaR; rfl
theorem image_graspCommonBetaR (T : ℕ) (c : ℤ) :
    Finset.univ.image (graspCommonBetaR T c) = {c} + Finset.Icc (0 : ℤ) ((T : ℤ) - 1) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, graspCommonBetaR_apply,
    Finset.mem_add, Finset.mem_singleton, Finset.mem_Icc]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨c, rfl, (t.1 : ℤ), ⟨by omega, by have := t.2; omega⟩, by linarith⟩,
    fun ⟨_, rfl, i, ⟨hi0, _⟩, _⟩ ↦ ⟨⟨i.toNat, by omega⟩, by simp; omega⟩⟩

/-- Common-interval $\mathsf{GRASP}$ satisfies all decodability and `T`-security conditions. -/
theorem graspCommon_isValidDegreeTable {K L T : ℕ} {P Q : Finset ℤ}
    (hP : P.card = K) (hQ : Q.card = L) (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q)
    (hPnn : ∀ p ∈ P, 0 ≤ p) (hQnn : ∀ q ∈ Q, 0 ≤ q) (hPQ : (P + Q).card = K * L)
    {c : ℤ} (hc : P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < c) :
    IsValidDegreeTable (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ)
      (graspCommonBetaR T c) := by
  have hc_pos : 0 < c := by
    have := hPnn _ (Finset.max'_mem P ⟨0, hP0⟩); have := hQnn _ (Finset.max'_mem Q ⟨0, hQ0⟩); omega
  refine ⟨redBlock_inj_of_card_add_eq hP hQ hPQ, Finset.disjoint_left.mpr fun z hr ho ↦ ?_,
    fun t₁ t₂ h ↦ by simp only [graspCommonBetaR_apply] at h; ext; omega,
    fun t₁ t₂ h ↦ by simp only [graspCommonBetaR_apply] at h; ext; omega⟩
  rcases mem_redBlockSet_iff.mp hr with ⟨k, ℓ, rfl⟩
  have hle := add_le_add (Finset.le_max' P _ (finsetMap_mem hP k))
    (Finset.le_max' Q _ (finsetMap_mem hQ ℓ))
  simp only [Finset.mem_union, mem_blueBlockSet_iff, mem_greenBlockSet_iff,
    mem_precompCornerSet_iff, graspCommonBetaR_apply] at ho
  rcases ho with (⟨k', _, _⟩ | ⟨_, ℓ', _⟩) | ⟨_, _, _⟩
  · have := hPnn _ (finsetMap_mem hP k'); omega
  · have := hQnn _ (finsetMap_mem hQ ℓ'); omega
  · omega

theorem graspCommon_isValidPrecompDegreeTable {K L T : ℕ} {P Q : Finset ℤ}
    (hP : P.card = K) (hQ : Q.card = L) (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q)
    (hPnn : ∀ p ∈ P, 0 ≤ p) (hQnn : ∀ q ∈ Q, 0 ≤ q) (hPQ : (P + Q).card = K * L)
    {c : ℤ} (hc : P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < c) :
    IsValidPrecompDegreeTable (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ)
      (graspCommonBetaR T c) :=
        (graspCommon_isValidDegreeTable hP hQ hP0 hQ0 hPnn hQnn hPQ hc).toPrecomp

/-- Exact decodability of `prodPoly` on a common-interval $\mathsf{GRASP}$ degree table. -/
theorem graspCommon_prodPoly_coeff_redBlock {F : Type*} [CommRing F] {K L T m p n : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    {P Q : Finset ℤ} (hP : P.card = K) (hQ : Q.card = L) (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q)
    (hPnn : ∀ x ∈ P, 0 ≤ x) (hQnn : ∀ y ∈ Q, 0 ≤ y) (hPQ : (P + Q).card = K * L)
    {c : ℤ} (hc : P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < c)
    (k : Fin K) (ℓ : Fin L) (i : Fin m) (j : Fin n) :
    ((prodPoly A R B S (fun k' ↦ (finsetMap hP k').toNat) (fun t ↦ (graspCommonBetaR T c t).toNat)
      (fun ℓ' ↦ (finsetMap hQ ℓ').toNat) (fun t ↦ (graspCommonBetaR T c t).toNat)) i j).coeff
        ((finsetMap hP k).toNat + (finsetMap hQ ℓ).toNat) = (A k * B ℓ) i j := by
  have hc_pos : 0 < c := by
    have := hPnn _ (Finset.max'_mem P ⟨0, hP0⟩); have := hQnn _ (Finset.max'_mem Q ⟨0, hQ0⟩); omega
  have hvalid := graspCommon_isValidDegreeTable (T := T) hP hQ hP0 hQ0 hPnn hQnn hPQ hc
  rw [← show (fun k' ↦ ((finsetMap hP k').toNat : ℤ)) = finsetMap hP from
      funext fun k' ↦ Int.toNat_of_nonneg (hPnn _ (finsetMap_mem hP k')),
    ← show (fun ℓ' ↦ ((finsetMap hQ ℓ').toNat : ℤ)) = finsetMap hQ from
      funext fun ℓ' ↦ Int.toNat_of_nonneg (hQnn _ (finsetMap_mem hQ ℓ')),
    ← show (fun t ↦ ((graspCommonBetaR T c t).toNat : ℤ)) = graspCommonBetaR T c from
      funext fun t ↦ Int.toNat_of_nonneg (by simp only [graspCommonBetaR_apply]; omega)] at hvalid
  exact prodPoly_coeff_redBlock A R B S hvalid k ℓ i j

/-- Precomputation server count for common-interval $\mathsf{GRASP}$. -/
theorem graspCommon_precompServerCount {K L T : ℕ} {P Q : Finset ℤ}
    (hP : P.card = K) (hQ : Q.card = L) (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q)
    (hPnn : ∀ p ∈ P, 0 ≤ p) (hQnn : ∀ q ∈ Q, 0 ≤ q) (hPQ : (P + Q).card = K * L)
    {c : ℤ} (hc : P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < c) :
    precompServerCount (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ) (graspCommonBetaR T c) =
      K * L + ((P + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) ∪
        (Q + Finset.Icc (0 : ℤ) ((T : ℤ) - 1))).card := by
  rw [precompServerCount_eq_add_union
    (graspCommon_isValidPrecompDegreeTable (T := T) hP hQ hP0 hQ0 hPnn hQnn hPQ hc),
    show blueBlockSet (finsetMap hP) (graspCommonBetaR T c) =
      (P + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)).image (c + ·) from by
        rw [blueBlockSet_eq, image_finsetMap, image_graspCommonBetaR, add_shift_eq_image],
    show greenBlockSet (graspCommonBetaR T c) (finsetMap hQ) =
      (Q + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)).image (c + ·) from by
        rw [greenBlockSet_eq, image_finsetMap, image_graspCommonBetaR, add_comm _ Q,
          add_shift_eq_image],
    ← Finset.image_union, Finset.card_image_of_injective _ (add_right_injective c)]

/-! ### Section 5 (`def:GRASP` Part 3): Unified $\mathsf{GRASP}$ -/

/-- Information exponents `α_I = [0 : a - 1] ∪ (aL + [0 : K - a - 1])` for unified
$\mathsf{GRASP}$. -/
def graspUnifiedAlphaI (K L a : ℕ) : Fin K → ℤ :=
  fun k ↦ if k.1 < a then (k.1 : ℤ) else (a : ℤ) * (L : ℤ) + ((k.1 - a : ℕ) : ℤ)
theorem graspUnifiedAlphaI_def (K L a : ℕ) : graspUnifiedAlphaI K L a =
    fun k ↦ if k.1 < a then (k.1 : ℤ) else (a : ℤ) * (L : ℤ) + ((k.1 - a : ℕ) : ℤ) := by
  unfold graspUnifiedAlphaI; rfl
@[simp] theorem graspUnifiedAlphaI_apply (K L a : ℕ) (k : Fin K) : graspUnifiedAlphaI K L a k =
    if k.1 < a then (k.1 : ℤ) else (a : ℤ) * (L : ℤ) + ((k.1 - a : ℕ) : ℤ) := by
  unfold graspUnifiedAlphaI; rfl

/-- Information exponents `β_I` (`ℓ ↦ a * ℓ`) for unified $\mathsf{GRASP}$. -/
def graspUnifiedBetaI (L a : ℕ) : Fin L → ℤ := fun ℓ ↦ (a : ℤ) * (ℓ.1 : ℤ)
theorem graspUnifiedBetaI_def (L a : ℕ) :
    graspUnifiedBetaI L a = fun ℓ ↦ (a : ℤ) * (ℓ.1 : ℤ) := by unfold graspUnifiedBetaI; rfl
@[simp] theorem graspUnifiedBetaI_apply (L a : ℕ) (ℓ : Fin L) :
    graspUnifiedBetaI L a ℓ = (a : ℤ) * (ℓ.1 : ℤ) := by unfold graspUnifiedBetaI; rfl

/-- Random exponents `α_R = 2aL + \gap(T; a, r)` for unified $\mathsf{GRASP}$. -/
def graspUnifiedAlphaR (L T a r : ℕ) : Fin T → ℤ := fun t ↦ (2 * a * L : ℤ) + gapSeq T a r t
theorem graspUnifiedAlphaR_def (L T a r : ℕ) : graspUnifiedAlphaR L T a r =
    fun t ↦ (2 * a * L : ℤ) + gapSeq T a r t := by unfold graspUnifiedAlphaR; rfl
theorem graspUnifiedAlphaR_apply (L T a r : ℕ) (t : Fin T) : graspUnifiedAlphaR L T a r t =
    (2 * a * L : ℤ) + gapSeq T a r t := by unfold graspUnifiedAlphaR; rfl

/-- Random exponents `β_R = 2aL + [0 : T - 1]` for unified $\mathsf{GRASP}$. -/
def graspUnifiedBetaR (L T a : ℕ) : Fin T → ℤ := fun t ↦ (2 * a * L : ℤ) + (t.1 : ℤ)
theorem graspUnifiedBetaR_def (L T a : ℕ) : graspUnifiedBetaR L T a =
    fun t ↦ (2 * a * L : ℤ) + (t.1 : ℤ) := by unfold graspUnifiedBetaR; rfl
@[simp] theorem graspUnifiedBetaR_apply (L T a : ℕ) (t : Fin T) :
    graspUnifiedBetaR L T a t = (2 * a * L : ℤ) + (t.1 : ℤ) := by unfold graspUnifiedBetaR; rfl

/-- Number of servers with precomputation for unified $\mathsf{GRASP}$. -/
def graspUnifiedPrecompServers (K L T a r : ℕ) : ℕ := precompServerCount
  (graspUnifiedAlphaI K L a) (graspUnifiedAlphaR L T a r)
  (graspUnifiedBetaI L a) (graspUnifiedBetaR L T a)
theorem graspUnifiedPrecompServers_def (K L T a r : ℕ) :
    graspUnifiedPrecompServers K L T a r = precompServerCount (graspUnifiedAlphaI K L a)
      (graspUnifiedAlphaR L T a r) (graspUnifiedBetaI L a) (graspUnifiedBetaR L T a) := by
  unfold graspUnifiedPrecompServers; rfl

theorem image_graspUnifiedAlphaI {K L a : ℕ} (ha : a ≤ K) :
    Finset.univ.image (graspUnifiedAlphaI K L a) = Finset.Icc (0 : ℤ) ((a : ℤ) - 1) ∪
      ({(a : ℤ) * (L : ℤ)} + Finset.Icc (0 : ℤ) (((K - a : ℕ) : ℤ) - 1)) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, graspUnifiedAlphaI_apply,
    Finset.mem_union, Finset.mem_Icc, Finset.mem_add, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩; have := k.2; split_ifs
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨_, rfl, ((k.1 - a : ℕ) : ℤ), ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨hz0, _⟩ | ⟨_, rfl, x, ⟨hx0, _⟩, h⟩)
    · exact ⟨⟨z.toNat, by omega⟩, by simp [show z.toNat < a by omega, Int.toNat_of_nonneg hz0]⟩
    · have hle : ¬a + x.toNat < a := by omega
      exact ⟨⟨a + x.toNat, by omega⟩, by simp [hle, Int.toNat_of_nonneg hx0, h]⟩

theorem image_graspUnifiedBetaI (L a : ℕ) : Finset.univ.image (graspUnifiedBetaI L a) =
    (Finset.Icc (0 : ℤ) ((L : ℤ) - 1)).image ((a : ℤ) * ·) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, graspUnifiedBetaI_apply,
    Finset.mem_Icc]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨(ℓ.1 : ℤ), ⟨by omega, by have := ℓ.2; omega⟩, h⟩,
    fun ⟨x, ⟨hx0, _⟩, h⟩ ↦ ⟨⟨x.toNat, by omega⟩, by simp [Int.toNat_of_nonneg hx0, h]⟩⟩

theorem image_graspUnifiedAlphaR (L T a r : ℕ) :
    Finset.univ.image (graspUnifiedAlphaR L T a r) = {(2 * a * L : ℤ)} + gapSet T a r := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, graspUnifiedAlphaR_apply,
    Finset.mem_add, Finset.mem_singleton, mem_gapSet_iff_exists]
  exact ⟨fun ⟨t, _⟩ ↦ ⟨_, rfl, gapSeq T a r t, ⟨t, rfl⟩, by linarith⟩,
    fun ⟨_, rfl, _, ⟨t, rfl⟩, _⟩ ↦ ⟨t, by linarith⟩⟩

theorem image_graspUnifiedBetaR (L T a : ℕ) : Finset.univ.image (graspUnifiedBetaR L T a) =
    {(2 * a * L : ℤ)} + Finset.Icc (0 : ℤ) ((T : ℤ) - 1) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, graspUnifiedBetaR_apply,
    Finset.mem_add, Finset.mem_singleton, Finset.mem_Icc]
  exact ⟨fun ⟨t, _⟩ ↦ ⟨_, rfl, (t.1 : ℤ), ⟨by omega, by have := t.2; omega⟩, by linarith⟩,
    fun ⟨_, rfl, x, ⟨hx0, _⟩, _⟩ ↦ ⟨⟨x.toNat, by omega⟩, by simp; omega⟩⟩

private lemma graspUnified_redBlock_lt {K L a : ℕ} (ha_lo : (K + 1) / 2 ≤ a)
    (k : Fin K) (ℓ : Fin L) :
    graspUnifiedAlphaI K L a k + graspUnifiedBetaI L a ℓ < (2 * a * L : ℤ) := by
  have hk := k.2; have hℓ := ℓ.2; have hb_le : K - a ≤ a := by omega
  simp only [graspUnifiedAlphaI_apply, graspUnifiedBetaI_apply]
  have hmul := Nat.mul_le_mul_left a (by omega : ℓ.1 + 1 ≤ L)
  split_ifs
  · exact_mod_cast (by nlinarith : k.1 + a * ℓ.1 < 2 * a * L)
  · have : k.1 - a < a := by omega
    exact_mod_cast (by nlinarith : a * L + (k.1 - a) + a * ℓ.1 < 2 * a * L)

private lemma graspUnifiedAlphaI_nonneg (K L a : ℕ) (k : Fin K) :
    0 ≤ graspUnifiedAlphaI K L a k := by rw [graspUnifiedAlphaI_apply]; split_ifs <;> positivity
private lemma graspUnified_sum_lt_mul {K L a : ℕ} {k : Fin K} (hk : k.1 < a) (ℓ : Fin L) :
    (k.1 : ℤ) + (a : ℤ) * ℓ.1 < (a : ℤ) * L := by
  have hmul := Nat.mul_le_mul_left a ℓ.2; exact_mod_cast (by nlinarith : k.1 + a * ℓ.1 < a * L)

/-- Unified $\mathsf{GRASP}$ satisfies all degree-table decodability and `T`-security conditions. -/
theorem graspUnified_isValidDegreeTable {K L T a r : ℕ} (_hK : 1 ≤ K) (_hL : 1 ≤ L)
    (ha_lo : (K + 1) / 2 ≤ a) (ha_hi : a ≤ K) (hr1 : 1 ≤ r) (hra : r ≤ a) :
    IsValidDegreeTable (graspUnifiedAlphaI K L a) (graspUnifiedAlphaR L T a r)
      (graspUnifiedBetaI L a) (graspUnifiedBetaR L T a) := by
  have hb_le : K - a ≤ a := by omega
  refine ⟨?_, Finset.disjoint_left.mpr ?_,
    fun t₁ t₂ h ↦ gapSeq_injective hr1 hra (add_left_cancel h),
    fun t₁ t₂ h ↦ by simp only [graspUnifiedBetaR_apply] at h; ext; omega⟩
  · intro ⟨k₁, ℓ₁⟩ ⟨k₂, ℓ₂⟩ hEq; simp only [graspUnifiedAlphaI_apply,
    graspUnifiedBetaI_apply] at hEq
    have hk₁ := k₁.2; have hk₂ := k₂.2
    by_cases h1 : k₁.1 < a <;> by_cases h2 : k₂.1 < a <;> simp only [h1, h2, ↓reduceIte] at hEq
    · rcases euclid_pair_inj h1 h2 hEq with ⟨hk, hℓ⟩; exact Prod.ext (Fin.ext hk) (Fin.ext hℓ)
    · have := graspUnified_sum_lt_mul h1 ℓ₁
      have : (0 : ℤ) ≤ ((k₂.1 - a : ℕ) : ℤ) + (a : ℤ) * ℓ₂.1 := (by positivity); omega
    · have := graspUnified_sum_lt_mul h2 ℓ₂
      have : (0 : ℤ) ≤ ((k₁.1 - a : ℕ) : ℤ) + (a : ℤ) * ℓ₁.1 := (by positivity); omega
    · rcases euclid_pair_inj (by omega) (by omega) (by linarith : ((k₁.1 - a : ℕ) : ℤ) +
        (a : ℤ) * ℓ₁.1 = ((k₂.1 - a : ℕ) : ℤ) + (a : ℤ) * ℓ₂.1) with ⟨_, hℓ⟩
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hℓ)
  · intro z hz_red hz_other; rcases mem_redBlockSet_iff.mp hz_red with ⟨k, ℓ, rfl⟩
    have hlt := graspUnified_redBlock_lt ha_lo k ℓ; rw [graspUnifiedBetaI_apply] at hlt
    simp only [Finset.mem_union, mem_blueBlockSet_iff, mem_greenBlockSet_iff,
      mem_precompCornerSet_iff, graspUnifiedBetaR_apply, graspUnifiedAlphaR_apply,
      graspUnifiedBetaI_apply] at hz_other
    rcases hz_other with (⟨k', t, hEq⟩ | ⟨t, ℓ', hEq⟩) | ⟨t, t', hEq⟩
    · have := graspUnifiedAlphaI_nonneg K L a k'; omega
    · have := gapSeq_nonneg T a r t; have : (0 : ℤ) ≤ (a : ℤ) * ℓ'.1 := (by positivity); linarith
    · have := gapSeq_nonneg T a r t; have : (0 : ℤ) ≤ (2 * a * L : ℤ) := (by positivity); linarith

/-- At `a = K`, unified $\mathsf{GRASP}$ uses the same precomputation server count as
`\mathsf{GASP}_r`. -/
theorem graspUnified_eq_gasp_at_K {K L T r : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    graspUnifiedPrecompServers K L T K r = gaspPrecompServers K L T r := by
  have hu := (graspUnified_isValidDegreeTable (T := T) hK hL (by omega) le_rfl hr1 hrK).toPrecomp
  have hg := (gasp_isValidDegreeTable (K := K) (L := L) (T := T) (r := r) hr1 hrK).toPrecomp
  rw [graspUnifiedPrecompServers_def, gaspPrecompServers_def,
    precompServerCount_eq_add_union hu, precompServerCount_eq_add_union hg]
  refine congrArg (K * L + ·) ?_
  rw [show blueBlockSet (graspUnifiedAlphaI K L K) (graspUnifiedBetaR L T K) ∪
      greenBlockSet (graspUnifiedAlphaR L T K r) (graspUnifiedBetaI L K) =
      (blueBlockSet (gaspAlphaI K) (gaspBetaR K L T) ∪
        greenBlockSet (gaspAlphaR K L T r) (gaspBetaI K L)).image ((K * L : ℤ) + ·) from by
    ext z; simp only [Finset.mem_union, Finset.mem_image, mem_blueBlockSet_iff,
      mem_greenBlockSet_iff, graspUnifiedAlphaI_apply, graspUnifiedBetaI_apply,
      graspUnifiedAlphaR_apply, graspUnifiedBetaR_apply, gaspAlphaI_apply, gaspBetaI_apply,
      gaspAlphaR_eq_add_gapSeq, gaspBetaR_apply]
    constructor
    · rintro (⟨k, t, rfl⟩ | ⟨t, ℓ, rfl⟩)
      · simp only [k.2, ↓reduceIte]; exact ⟨_, Or.inl ⟨k, t, rfl⟩, by ring⟩
      · exact ⟨_, Or.inr ⟨t, ℓ, rfl⟩, by ring⟩
    · rintro ⟨w, (⟨k, t, rfl⟩ | ⟨t, ℓ, rfl⟩), rfl⟩
      · exact Or.inl ⟨k, t, by simp only [k.2, ↓reduceIte]; ring⟩
      · exact Or.inr ⟨t, ℓ, by ring⟩,
    Finset.card_image_of_injective _ (add_right_injective (K * L : ℤ))]

/-! ### Section 5 (`def:GRASP` Part 2 & Eq. `(12)`): Split $\mathsf{GRASP}$ -/

/-- Oriented precomputation server count for split $\mathsf{GRASP}$ (`a = (K + 1) / 2`,
`r = min a T`). -/
def graspSplitOrientPrecompServers (K L T : ℕ) : ℕ :=
  graspUnifiedPrecompServers K L T ((K + 1) / 2) (min ((K + 1) / 2) T)
theorem graspSplitOrientPrecompServers_def (K L T : ℕ) : graspSplitOrientPrecompServers K L T =
    graspUnifiedPrecompServers K L T ((K + 1) / 2) (min ((K + 1) / 2) T) := by
  unfold graspSplitOrientPrecompServers; rfl

/-- Symmetrized server count `N_{split}^{pre}` for split $\mathsf{GRASP}$. -/
def graspSplitPrecompServers (K L T : ℕ) : ℕ :=
  min (graspSplitOrientPrecompServers K L T) (graspSplitOrientPrecompServers L K T)
theorem graspSplitPrecompServers_def (K L T : ℕ) : graspSplitPrecompServers K L T =
    min (graspSplitOrientPrecompServers K L T) (graspSplitOrientPrecompServers L K T) := by
  unfold graspSplitPrecompServers; rfl

private lemma gapSeq_eq_val_of_min {T a : ℕ} (t : Fin T) : gapSeq T a (min a T) t = (t.1 : ℤ) := by
  rw [gapSeq_apply]; by_cases haT : a ≤ T
  · rw [Nat.min_eq_left haT]; exact_mod_cast Nat.div_add_mod t.1 a
  · rw [Nat.min_eq_right (by omega), Nat.div_eq_of_lt t.2, Nat.mod_eq_of_lt t.2]; simp
private lemma graspUnifiedAlphaI_strictMono {K L a : ℕ} (hL : 1 ≤ L) :
    StrictMono (graspUnifiedAlphaI K L a) := by
  intro k₁ k₂ hk; simp only [graspUnifiedAlphaI_apply]; split_ifs with h1 h2 h2
  · exact Int.ofNat_lt.mpr hk
  · have := Nat.mul_le_mul_left a hL; have : (0 : ℤ) ≤ ((k₂.1 - a : ℕ) : ℤ) := by positivity
    omega
  · exfalso; have : k₁.1 < k₂.1 := hk; omega
  · have : k₁.1 < k₂.1 := hk; omega
private lemma graspUnifiedBetaI_strictMono {L a : ℕ} (ha : 1 ≤ a) :
    StrictMono (graspUnifiedBetaI L a) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h) (by omega)

theorem graspSplitOrient_isValidDegreeTable {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    IsValidDegreeTable (graspUnifiedAlphaI K L ((K + 1) / 2))
      (graspUnifiedAlphaR L T ((K + 1) / 2) (min ((K + 1) / 2) T))
      (graspUnifiedBetaI L ((K + 1) / 2)) (graspUnifiedBetaR L T ((K + 1) / 2)) :=
  graspUnified_isValidDegreeTable hK hL le_rfl (by omega) (le_min (by omega) hT)
    (Nat.min_le_left _ _)

/-- Identification of oriented split $\mathsf{GRASP}$ as a common-interval $\mathsf{GRASP}$ code. -/
theorem graspSplitOrient_eq_commonInterval {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    let a := (K + 1) / 2; let P := Finset.univ.image (graspUnifiedAlphaI K L a)
    let Q := Finset.univ.image (graspUnifiedBetaI L a)
    have hP : P.card = K := by rw [Finset.card_image_of_injective _
      (graspUnifiedAlphaI_strictMono hL).injective, Finset.card_univ, Fintype.card_fin]
    have hQ : Q.card = L := by rw [Finset.card_image_of_injective _
      (graspUnifiedBetaI_strictMono (by omega)).injective, Finset.card_univ, Fintype.card_fin]
    have hP0 : (0 : ℤ) ∈ P := Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _,
      by simp [graspUnifiedAlphaI_apply, show 0 < a by omega]⟩
    have hQ0 : (0 : ℤ) ∈ Q := Finset.mem_image.mpr ⟨⟨0, hL⟩, Finset.mem_univ _,
      by simp [graspUnifiedBetaI_apply]⟩
    P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < (2 * a * L : ℤ) ∧ graspUnifiedAlphaI K L a = finsetMap hP ∧
      graspUnifiedBetaI L a = finsetMap hQ ∧
      graspUnifiedAlphaR L T a (min a T) = graspCommonBetaR T (2 * a * L : ℤ) ∧
      graspUnifiedBetaR L T a = graspCommonBetaR T (2 * a * L : ℤ) ∧
      graspSplitOrientPrecompServers K L T = precompServerCount (finsetMap hP)
        (graspCommonBetaR T (2 * a * L : ℤ)) (finsetMap hQ) (graspCommonBetaR T (2 * a * L : ℤ))
          := by
  intro a P Q hP hQ hP0 hQ0
  have hmax_lt : P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < (2 * a * L : ℤ) := by
    rcases Finset.mem_image.mp (Finset.max'_mem P ⟨0, hP0⟩) with ⟨k, _, hk⟩
    rcases Finset.mem_image.mp (Finset.max'_mem Q ⟨0, hQ0⟩) with ⟨ℓ, _, hℓ⟩
    rw [← hk, ← hℓ]; exact graspUnified_redBlock_lt le_rfl k ℓ
  have hαI : graspUnifiedAlphaI K L a = finsetMap hP := Finset.orderEmbOfFin_unique hP
    (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)) (graspUnifiedAlphaI_strictMono hL)
  have hβI : graspUnifiedBetaI L a = finsetMap hQ := Finset.orderEmbOfFin_unique hQ
    (fun ℓ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))
      (graspUnifiedBetaI_strictMono (by omega))
  have hαR : graspUnifiedAlphaR L T a (min a T) = graspCommonBetaR T (2 * a * L : ℤ) := by
    funext t; rw [graspUnifiedAlphaR_apply, gapSeq_eq_val_of_min, graspCommonBetaR_apply]
  have hβR : graspUnifiedBetaR L T a = graspCommonBetaR T (2 * a * L : ℤ) := by
    funext t; rw [graspUnifiedBetaR_apply, graspCommonBetaR_apply]
  refine ⟨hmax_lt, hαI, hβI, hαR, hβR, ?_⟩
  rw [graspSplitOrientPrecompServers_def, graspUnifiedPrecompServers_def, hαI, hβI, hαR, hβR]

private lemma image_graspUnifiedAlphaI_Icc {K L a : ℕ} (ha : a ≤ K) (haL : 1 ≤ a * L) :
    Finset.univ.image (graspUnifiedAlphaI K L a) = Finset.Icc (0 : ℤ) ((a : ℤ) - 1) ∪
      Finset.Icc ((a * L : ℕ) : ℤ) ((a * L + (K - a) - 1 : ℕ) : ℤ) := by
  rw [image_graspUnifiedAlphaI ha]; ext z
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_add, Finset.mem_singleton]
  have hmul : ((a * L : ℕ) : ℤ) = (a : ℤ) * L := Nat.cast_mul a L
  have hcast : ((a * L + (K - a) - 1 : ℕ) : ℤ) = (a : ℤ) * L + ((K - a : ℕ) : ℤ) - 1 := by omega
  constructor
  · rintro (h | ⟨_, rfl, _, _, rfl⟩) <;> [exact Or.inl h; exact Or.inr ⟨by omega, by omega⟩]
  · rintro (h | ⟨_, _⟩) <;>
      [exact Or.inl h; exact Or.inr ⟨(a : ℤ) * L, rfl, z -
        (a : ℤ) * L, ⟨by omega, by omega⟩, by ring⟩]

private lemma image_graspUnifiedBetaI_range (L a : ℕ) : Finset.univ.image (graspUnifiedBetaI L a) =
    (Finset.range L).image (fun ℓ : ℕ ↦ (a : ℤ) * (ℓ : ℤ)) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
    graspUnifiedBetaI_apply]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ.1, ℓ.2, h⟩, fun ⟨ℓ, hℓ, h⟩ ↦ ⟨⟨ℓ, hℓ⟩, h⟩⟩

private lemma graspSplit_union_card_le {K L T : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (haT : (K + 1) / 2 ≤ T) :
    ((Finset.univ.image (graspUnifiedAlphaI K L ((K + 1) / 2)) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) ∪
      (Finset.univ.image (graspUnifiedBetaI L ((K + 1) / 2)) +
        Finset.Icc (0 : ℤ) ((T : ℤ) - 1))).card = T + (K - 1 + (L - 1) * ((K + 1) / 2)) := by
  set a := (K + 1) / 2; set b := K - a; set s := K - 1 + (L - 1) * a
  have hL1a : (L - 1) * a + a = a * L := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hL, mul_comm]
  have hs_eq : s = a * L + b - 1 := by dsimp [s, b]; omega
  have haL_le_s : a * (L - 1) ≤ s := by have := Nat.mul_comm (L - 1) a; dsimp [s]; omega
  have hunion : (Finset.univ.image (graspUnifiedAlphaI K L a) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) ∪
      (Finset.univ.image (graspUnifiedBetaI L a) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) =
      Finset.Icc (0 : ℤ) ((s + T - 1 : ℕ) : ℤ) := by
    rw [image_graspUnifiedAlphaI_Icc (by omega) (Nat.mul_pos (by omega) hL),
      image_graspUnifiedBetaI_range]
    ext z; simp only [Finset.mem_union, Finset.mem_add, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    have hmul : ((a * L : ℕ) : ℤ) = (a : ℤ) * L := Nat.cast_mul a L
    constructor
    · rintro (⟨_, hp1 | hp2, _, _, rfl⟩ | ⟨_, ⟨ℓ, hℓ, rfl⟩, _, _, rfl⟩)
      · have : a - 1 ≤ s := by dsimp [s]; omega
        omega
      · omega
      · have := Nat.mul_le_mul_left a (by omega : ℓ ≤ L - 1)
        have : (a : ℤ) * ℓ ≤ s := by exact_mod_cast (by omega : a * ℓ ≤ s)
        omega
    · rintro ⟨hz0, hzs⟩; by_cases hz_lt : z < (a : ℤ) * L
      · set n := z.toNat; have hn : (n : ℤ) = z := Int.toNat_of_nonneg hz0
        have hℓ : n / a < L := by
          by_contra h
          have := Nat.mul_le_mul_left a (by omega : L ≤ n / a); have := Nat.mul_div_le n a; omega
        have hmod : n % a < T := lt_of_lt_of_le (Nat.mod_lt n (by omega)) haT
        have hdm : (a : ℤ) * ((n / a : ℕ) : ℤ) + ((n % a : ℕ) : ℤ) = z :=
          (by exact_mod_cast (by have := Nat.div_add_mod n a; omega :
            a * (n / a) + n % a = n) : (a : ℤ) * _ + _ = (n : ℤ)).trans hn
        exact Or.inr ⟨_, ⟨n / a, hℓ, rfl⟩, ((n % a : ℕ) : ℤ), ⟨by omega, by omega⟩, hdm⟩
      · exact Or.inl ⟨min z ((a : ℤ) * L + b - 1), Or.inr ⟨by omega, by omega⟩,
          z - min z ((a : ℤ) * L + b - 1), ⟨by omega, by omega⟩, by ring⟩
  rw [hunion, Int.card_Icc]; omega

private lemma graspSplit_union_card_gt {K L T : ℕ} (hK : 1 ≤ K) (hL : 2 ≤ L) (hT : 1 ≤ T)
    (hTa : T < (K + 1) / 2) :
    ((Finset.univ.image (graspUnifiedAlphaI K L ((K + 1) / 2)) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) ∪
      (Finset.univ.image (graspUnifiedBetaI L ((K + 1) / 2)) +
        Finset.Icc (0 : ℤ) ((T : ℤ) - 1))).card = T + (K - 1 + (L - 1) * T) := by
  set a := (K + 1) / 2; set b := K - a; set P := Finset.univ.image (graspUnifiedAlphaI K L a)
  set Q := Finset.univ.image (graspUnifiedBetaI L a); set I := Finset.Icc (0 : ℤ) ((T : ℤ) - 1)
  have hmul : ((a * L : ℕ) : ℤ) = (a : ℤ) * L := Nat.cast_mul a L
  set P₁ := Finset.Icc (0 : ℤ) ((a + T - 2 : ℕ) : ℤ)
  set P₂ := Finset.Icc ((a * L : ℕ) : ℤ) ((a * L + b + T - 2 : ℕ) : ℤ)
  have hP_add : P + I = P₁ ∪ P₂ := by
    dsimp only [P]
    rw [image_graspUnifiedAlphaI_Icc (by omega) (Nat.mul_pos (by omega) (by omega)),
      Finset.union_add,
      show Finset.Icc (0 : ℤ) ((a : ℤ) - 1) + I = P₁ from by
        rw [Icc_add_Icc_int (by omega) (by omega)]; congr 1; omega,
      show Finset.Icc ((a * L : ℕ) : ℤ) ((a * L + b - 1 : ℕ) : ℤ) + I = P₂ from by
        rw [Icc_add_Icc_int (by omega) (by omega)]; congr 1; omega]
  have hcP : (P + I).card = K + 2 * T - 2 := by
    rw [hP_add, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [P₁, P₂, Finset.mem_Icc] at h1 h2; have := Nat.mul_le_mul_left a hL; omega)]
    simp only [P₁, P₂, Int.card_Icc]; omega
  have hm (ℓ : ℕ) : (a : ℤ) * ℓ = ((ℓ * a : ℕ) : ℤ) := by push_cast; ring
  have hQ_add : Q + I = (Finset.range L).biUnion
      (fun ℓ ↦ Finset.Icc ((ℓ * a : ℕ) : ℤ) ((ℓ * a + T - 1 : ℕ) : ℤ)) := by
    dsimp only [Q]
    rw [image_graspUnifiedBetaI_range]
    ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_Icc, I]
    exact ⟨fun ⟨_, ⟨ℓ, hℓ, rfl⟩, y, hy, hyz⟩ ↦
        ⟨ℓ, hℓ, by have := hm ℓ; omega, by have := hm ℓ; omega⟩,
      fun ⟨ℓ, hℓ, hz⟩ ↦ ⟨_, ⟨ℓ, hℓ, rfl⟩, z - (a : ℤ) * ℓ,
        ⟨by have := hm ℓ; omega, by have := hm ℓ; omega⟩, by ring⟩⟩
  have hcQ : (Q + I).card = L * T := by
    have hdisjQ : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint
        (fun ℓ ↦ Finset.Icc ((ℓ * a : ℕ) : ℤ) ((ℓ * a + T - 1 : ℕ) : ℤ)) := by
      intro ℓ₁ _ ℓ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      have hstep (u v : ℕ) (huv : u < v) : u * a + a ≤ v * a := by
        nlinarith [Nat.mul_le_mul_right a huv]
      rcases lt_or_gt_of_ne hne with h | h <;> [have := hstep _ _ h; have := hstep _ _ h] <;> omega
    rw [hQ_add, Finset.card_biUnion hdisjQ, Finset.sum_congr rfl (fun ℓ _ ↦ by
      rw [Int.card_Icc]; omega : ∀ ℓ ∈ Finset.range L, _ = T),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  set J₀ := Finset.Icc (0 : ℤ) ((T - 1 : ℕ) : ℤ); set J₁ := Finset.Icc (a : ℤ) ((a + T - 2 : ℕ) : ℤ)
  have hPQ_inter : (P + I) ∩ (Q + I) = J₀ ∪ J₁ := by
    rw [hP_add, hQ_add]; ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_Icc, P₁, P₂, J₀, J₁]
    constructor
    · rintro ⟨hzP, ℓ, hℓL, hzQ⟩; by_cases h0 : ℓ = 0
      · subst h0; left; simpa using hzQ
      · by_cases h1 : ℓ = 1
        · subst h1; right; rcases hzP with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := Nat.mul_le_mul_left a hL; omega
        · exfalso; rcases hzP with ⟨_, _⟩ | ⟨_, _⟩
          · have := Nat.mul_le_mul_right a (by omega : 2 ≤ ℓ); omega
          · have hle1 : ℓ * a + a ≤ a * L := by
              calc
                ℓ * a + a = (ℓ + 1) * a := by ring
                _ ≤ L * a := Nat.mul_le_mul_right a (by omega)
                _ = a * L := mul_comm L a
            omega
    · rintro (⟨hz0, _⟩ | ⟨hz0, _⟩) <;>
        [exact ⟨Or.inl ⟨hz0, by omega⟩, 0, by omega, by omega, by omega⟩;
          exact ⟨Or.inl ⟨by omega, by omega⟩, 1, by omega, by omega, by omega⟩]
  have hc_inter : ((P + I) ∩ (Q + I)).card = 2 * T - 1 := by
    rw [hPQ_inter, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h0 h1 ↦ by
      simp only [J₀, J₁, Finset.mem_Icc] at h0 h1; omega), Int.card_Icc, Int.card_Icc]
    by_cases hT1 : T = 1 <;> [subst hT1; skip] <;> omega
  have hie := Finset.card_union_add_card_inter (P + I) (Q + I)
  have hL1T : (L - 1) * T + T = L * T := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  omega

/-- Closed-form server count for oriented split $\mathsf{GRASP}$ (`1 ≤ K, L, T`). -/
theorem graspSplitOrientPrecompServers_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    graspSplitOrientPrecompServers K L T = K * L + T + (K - 1 + (L - 1) * min T ((K + 1) / 2)) := by
  set a := (K + 1) / 2
  have hvalid := (graspSplitOrient_isValidDegreeTable (K := K) (L := L) (T := T) hK hL hT).toPrecomp
  rw [graspSplitOrientPrecompServers_def, graspUnifiedPrecompServers_def,
    precompServerCount_eq_add_union hvalid, add_assoc]
  refine congrArg (K * L + ·) ?_
  have hαR : graspUnifiedAlphaR L T a (min a T) = graspCommonBetaR T (2 * a * L : ℤ) := by
    funext t; rw [graspUnifiedAlphaR_apply, gapSeq_eq_val_of_min, graspCommonBetaR_apply]
  have hβR : graspUnifiedBetaR L T a = graspCommonBetaR T (2 * a * L : ℤ) := by
    funext t; rw [graspUnifiedBetaR_apply, graspCommonBetaR_apply]
  rw [hαR, hβR, blueBlockSet_eq, greenBlockSet_eq, image_graspCommonBetaR,
    add_shift_eq_image _ _, add_comm _ (Finset.univ.image _), add_shift_eq_image _ _,
    ← Finset.image_union, Finset.card_image_of_injective _ (add_right_injective _)]
  by_cases hL1 : L = 1
  · subst hL1
    rw [show Finset.univ.image (graspUnifiedAlphaI K 1 a) = Finset.Icc 0 ((K : ℤ) - 1) from by
        rw [image_graspUnifiedAlphaI_Icc (by omega) (by omega)]
        ext z; simp only [Finset.mem_union, Finset.mem_Icc, mul_one]; omega,
      show Finset.univ.image (graspUnifiedBetaI 1 a) =
        {0} from by ext z; simp [graspUnifiedBetaI_apply],
      show (Finset.Icc 0 ((K : ℤ) - 1) + Finset.Icc 0 ((T : ℤ) - 1)) ∪
          ({0} + Finset.Icc 0 ((T : ℤ) - 1)) = Finset.Icc 0 ((K + T - 2 : ℕ) : ℤ) from by
        rw [Icc_add_Icc_int (by omega) (by omega), zero_add_finset]
        ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Int.card_Icc]; simp; omega
  · by_cases hK1 : K = 1
    · subst hK1
      rw [show a = 1 by rfl, show Finset.univ.image (graspUnifiedAlphaI 1 L 1) = {0} from by
          ext z; simp [graspUnifiedAlphaI_apply],
        show Finset.univ.image (graspUnifiedBetaI L 1) = Finset.Icc (0 : ℤ) ((L : ℤ) - 1) from by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, graspUnifiedBetaI_apply,
            Nat.cast_one, one_mul, Finset.mem_Icc]
          exact ⟨fun ⟨ℓ, _⟩ ↦ ⟨by omega, by have := ℓ.2; omega⟩,
            fun ⟨h0, _⟩ ↦ ⟨⟨z.toNat, by omega⟩, Int.toNat_of_nonneg h0⟩⟩,
        show ({0} + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) ∪
            (Finset.Icc (0 : ℤ) ((L : ℤ) - 1) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)) =
            Finset.Icc (0 : ℤ) ((L + T - 2 : ℕ) : ℤ) from by
          rw [Icc_add_Icc_int (by omega) (by omega), zero_add_finset]
          ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        Int.card_Icc, Nat.min_eq_right hT]; omega
    · by_cases haT : a ≤ T
      · rw [Nat.min_eq_right haT]; exact graspSplit_union_card_le (by omega) hL hT haT
      · rw [Nat.min_eq_left (by omega)]; exact graspSplit_union_card_gt hK (by omega) hT (by omega)

/-- Closed-form server count for split $\mathsf{GRASP}$ (Eq. `(12)`, `eq:split_count`). -/
theorem graspSplitPrecompServers_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    graspSplitPrecompServers K L T = K * L + T + min
      (L - 1 + (K - 1) * min T ((L + 1) / 2)) (K - 1 + (L - 1) * min T ((K + 1) / 2)) := by
  rw [graspSplitPrecompServers_def, graspSplitOrientPrecompServers_eq hK hL hT,
    graspSplitOrientPrecompServers_eq hL hK hT, Nat.mul_comm L K, Nat.min_comm]; omega

/-! ### Section 5.1 & Figure 4 (`thm:grasp4L4`, `tab:GRASP_examples2`): The `(4, L, 4)` Family -/

/-- Information exponents `α_I = (0, 1, 2L, 2L + 1)` for `(4, L, 4)` $\mathsf{GRASP}$. -/
def grasp4L4AlphaI (L : ℕ) : Fin 4 → ℤ := graspUnifiedAlphaI 4 L 2
/-- Information exponents `β_I = (0, 2, ..., 2(L - 1))` for `(4, L, 4)` $\mathsf{GRASP}$. -/
def grasp4L4BetaI (L : ℕ) : Fin L → ℤ := graspUnifiedBetaI L 2
/-- Random exponents `α_R = (4L, 4L + 2, 4L + 4, 4L + 6)` for `(4, L, 4)` $\mathsf{GRASP}$. -/
def grasp4L4AlphaR (L : ℕ) : Fin 4 → ℤ := graspUnifiedAlphaR L 4 2 1
/-- Random exponents `β_R = (4L, 4L + 1, 4L + 2, 4L + 3)` for `(4, L, 4)` $\mathsf{GRASP}$. -/
def grasp4L4BetaR (L : ℕ) : Fin 4 → ℤ := graspUnifiedBetaR L 4 2

theorem grasp4L4AlphaI_eq_vec (L : ℕ) :
    grasp4L4AlphaI L = ![0, 1, 2 * (L : ℤ), 2 * (L : ℤ) + 1] := by
  funext k; unfold grasp4L4AlphaI; fin_cases k <;> simp [graspUnifiedAlphaI_apply]
@[simp] theorem grasp4L4BetaI_apply (L : ℕ) (ℓ : Fin L) : grasp4L4BetaI L ℓ = 2 * (ℓ.1 : ℤ) := by
  unfold grasp4L4BetaI; rw [graspUnifiedBetaI_apply]; ring
@[simp] theorem grasp4L4AlphaR_apply (L : ℕ) (t : Fin 4) :
    grasp4L4AlphaR L t = 4 * (L : ℤ) + 2 * (t.1 : ℤ) := by
  unfold grasp4L4AlphaR; simp only [graspUnifiedAlphaR_apply, gapSeq_apply, Nat.div_one,
    Nat.mod_one]
  ring
@[simp] theorem grasp4L4BetaR_apply (L : ℕ) (t : Fin 4) :
    grasp4L4BetaR L t = 4 * (L : ℤ) + (t.1 : ℤ) := by
  unfold grasp4L4BetaR; simp only [graspUnifiedBetaR_apply]; ring

/-- Theorem 7 (`thm:grasp4L4`), validity for `2 ≤ L`. -/
theorem grasp4L4_isValidDegreeTable {L : ℕ} (hL : 2 ≤ L) :
    IsValidDegreeTable (grasp4L4AlphaI L) (grasp4L4AlphaR L) (grasp4L4BetaI L) (grasp4L4BetaR L) :=
  graspUnified_isValidDegreeTable (by omega) (by omega) (by omega) (by omega) (le_refl 1) (by omega)

/-- Theorem 7 (`thm:grasp4L4`), server count: `5 * L + 7` for `2 ≤ L`. -/
theorem grasp4L4_precompServerCount {L : ℕ} (hL : 2 ≤ L) :
    precompServerCount (grasp4L4AlphaI L) (grasp4L4AlphaR L)
      (grasp4L4BetaI L) (grasp4L4BetaR L) = 5 * L + 7 := by
  rw [precompServerCount_eq_add_union (grasp4L4_isValidDegreeTable hL).toPrecomp]
  set E := blueBlockSet (grasp4L4AlphaI L) (grasp4L4BetaR L) ∪
    greenBlockSet (grasp4L4AlphaR L) (grasp4L4BetaI L)
  set RB := (Finset.Icc (0 : ℤ) ((L + 2 : ℕ) : ℤ)).image (fun m ↦ 4 * (L : ℤ) + 2 * m)
  set O : Finset ℤ := {4 * (L : ℤ) + 1, 4 * (L : ℤ) + 3, 6 * (L : ℤ) + 1, 6 * (L : ℤ) + 3}
  have hE_eq : E = RB ∪ O := by
    ext z; simp only [E, Finset.mem_union, mem_blueBlockSet_iff, mem_greenBlockSet_iff,
      Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, RB, O]
    constructor
    · rintro (⟨k, t, rfl⟩ | ⟨t, ℓ, rfl⟩)
      · have hk_eq : grasp4L4AlphaI L k =
            2 * (L : ℤ) * ((k.1 / 2 : ℕ) : ℤ) + ((k.1 % 2 : ℕ) : ℤ) := by
          fin_cases k <;> simp [grasp4L4AlphaI_eq_vec]
        have hk4 := k.2; have ht4 := t.2; rw [hk_eq, grasp4L4BetaR_apply]
        rcases (by omega : k.1 / 2 = 0 ∨ k.1 / 2 = 1) with hq | hq <;> rw [hq]
        · by_cases hs : (k.1 % 2 + t.1) % 2 = 0
          · exact Or.inl ⟨(((k.1 % 2 + t.1) / 2 : ℕ) : ℤ), ⟨by omega, by omega⟩, by simp; omega⟩
          · exact Or.inr (by simp; omega)
        · by_cases hs : (k.1 % 2 + t.1) % 2 = 0
          · exact Or.inl ⟨(L : ℤ) + (((k.1 % 2 + t.1) / 2 : ℕ) : ℤ), ⟨by omega, by omega⟩,
              by simp; omega⟩
          · exact Or.inr (by simp; omega)
      · rw [grasp4L4AlphaR_apply, grasp4L4BetaI_apply]
        exact Or.inl ⟨(t.1 + ℓ.1 : ℕ), ⟨by omega, by have := t.2; have := ℓ.2; omega⟩,
          by push_cast; ring⟩
    · rintro (⟨m, ⟨hm0, _⟩, rfl⟩ | hO)
      · set n := m.toNat; have hn : (n : ℤ) = m := Int.toNat_of_nonneg hm0
        by_cases hn_lt : n < L
        · right; exact ⟨⟨0, by omega⟩, ⟨n, hn_lt⟩, by simp [hn]⟩
        · right; refine ⟨⟨n - (L - 1), by omega⟩, ⟨L - 1, by omega⟩, ?_⟩
          have h1 : ((n - (L - 1) : ℕ) : ℤ) = (n : ℤ) - ((L : ℤ) - 1) := by omega
          have h2 : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
          simp [h1, h2, hn]; ring
      · left; rcases hO with rfl | rfl | rfl | rfl
        · exact ⟨0, 1, by simp [grasp4L4AlphaI_eq_vec]⟩
        · exact ⟨0, 3, by simp [grasp4L4AlphaI_eq_vec]⟩
        · exact ⟨2, 1, by simp [grasp4L4AlphaI_eq_vec]; ring⟩
        · exact ⟨2, 3, by simp [grasp4L4AlphaI_eq_vec]; ring⟩
  have hdisj : Disjoint RB O := Finset.disjoint_left.mpr fun z hzRB hzO ↦ by
    simp only [RB, O, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hzRB hzO
    rcases hzRB with ⟨_, _, rfl⟩; rcases hzO with h | h | h | h <;> omega
  have hcRB : RB.card = L + 3 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Int.card_Icc]; omega
  have hcO : O.card = 4 := by
    dsimp [O]; rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  rw [hE_eq, Finset.card_union_of_disjoint hdisj, hcRB, hcO]; omega

/-- Figure 4 (`tab:GRASP_examples2`) `(3, 4, 4)` transposed table: `N = 32` and `N^{pre} = 22`. -/
theorem example_GRASP_344 :
    serverCount (grasp4L4BetaI 3) (grasp4L4BetaR 3) (grasp4L4AlphaI 3) (grasp4L4AlphaR 3) = 32 ∧
    precompServerCount (grasp4L4BetaI 3) (grasp4L4BetaR 3)
      (grasp4L4AlphaI 3) (grasp4L4AlphaR 3) = 22 := by
  rw [serverCount_def, fullTableSet_def, precompServerCount_def, activeTableSet_def,
    show redBlockSet (grasp4L4BetaI 3) (grasp4L4AlphaI 3) = Finset.Icc 0 11 from by
      ext z; simp [mem_redBlockSet_iff, grasp4L4AlphaI_eq_vec, Fin.exists_fin_succ]; omega,
    show blueBlockSet (grasp4L4BetaI 3) (grasp4L4AlphaR 3) = {12, 14, 16, 18, 20, 22} from by
      ext z; simp [mem_blueBlockSet_iff, Fin.exists_fin_succ]; omega,
    show greenBlockSet (grasp4L4BetaR 3) (grasp4L4AlphaI 3) =
        {12, 13, 14, 15, 16, 18, 19, 20, 21, 22} from by
      ext z; simp [mem_greenBlockSet_iff, grasp4L4AlphaI_eq_vec, Fin.exists_fin_succ]; omega,
    show precompCornerSet (grasp4L4BetaR 3) (grasp4L4AlphaR 3) = Finset.Icc 24 33 from by
      ext z; simp [mem_precompCornerSet_iff, Fin.exists_fin_succ]; omega]
  decide

/-- Figure 4 (`tab:GRASP_examples2`) `(4, 4, 4)` table: `N = 37` and `N^{pre} = 27`. -/
theorem example_GRASP_444 :
    serverCount (grasp4L4AlphaI 4) (grasp4L4AlphaR 4) (grasp4L4BetaI 4) (grasp4L4BetaR 4) = 37 ∧
    precompServerCount (grasp4L4AlphaI 4) (grasp4L4AlphaR 4)
      (grasp4L4BetaI 4) (grasp4L4BetaR 4) = 27 := by
  rw [serverCount_def, fullTableSet_def, precompServerCount_def, activeTableSet_def,
    show redBlockSet (grasp4L4AlphaI 4) (grasp4L4BetaI 4) = Finset.Icc 0 15 from by
      ext z; simp [mem_redBlockSet_iff, grasp4L4AlphaI_eq_vec, Fin.exists_fin_succ]; omega,
    show blueBlockSet (grasp4L4AlphaI 4) (grasp4L4BetaR 4) =
        {16, 17, 18, 19, 20, 24, 25, 26, 27, 28} from by
      ext z; simp [mem_blueBlockSet_iff, grasp4L4AlphaI_eq_vec, Fin.exists_fin_succ]; omega,
    show greenBlockSet (grasp4L4AlphaR 4) (grasp4L4BetaI 4) = {16, 18, 20, 22, 24, 26, 28} from by
      ext z; simp [mem_greenBlockSet_iff, Fin.exists_fin_succ]; omega,
    show precompCornerSet (grasp4L4AlphaR 4) (grasp4L4BetaR 4) = Finset.Icc 32 41 from by
      ext z; simp [mem_precompCornerSet_iff, Fin.exists_fin_succ]; omega]
  decide

/-- Exact `\mathsf{GASP}_r` precomputation counts in `(4, L, 4)` for `3 ≤ L`. -/
theorem gaspPrecompServers_4_L_4 {L : ℕ} (hL : 3 ≤ L) :
    gaspPrecompServers 4 L 4 1 = 5 * L + 8 ∧ gaspPrecompServers 4 L 4 2 = 6 * L + 5 ∧
    gaspPrecompServers 4 L 4 3 = 7 * L + 2 ∧ gaspPrecompServers 4 L 4 4 = 8 * L := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [gaspPrecompServers_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
     simp only [show (4 + 4 - 1) / 4 = 1 by decide, show (4 + 4 - 1) % 4 = 3 by decide,
       Nat.div_one, show 4 / 2 = 2 by decide, show 4 % 2 = 0 by decide, show 4 % 3 = 1 by decide]
     rw [ite_eq_left_iff.mpr (by omega)]; omega)

/-- Exact `\mathsf{GASP}_r` precomputation counts in `(L, 4, 4)` for `4 ≤ L`. -/
theorem gaspPrecompServers_L_4_4 {L : ℕ} (hL : 4 ≤ L) :
    gaspPrecompServers L 4 4 1 = 5 * L + 8 ∧ gaspPrecompServers L 4 4 2 = 5 * L + 9 ∧
    gaspPrecompServers L 4 4 3 = 5 * L + 10 ∧ gaspPrecompServers L 4 4 4 = 5 * L + 12 := by
  have hV : (L + 4 - 1) / L = 1 := by rw [Nat.div_eq_iff (by omega)]; omega
  have hK₀ : (L + 4 - 1) % L = 3 := by
    have := Nat.div_add_mod' (L + 4 - 1) L; rw [hV] at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [gaspPrecompServers_eq (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega), hV, hK₀]; norm_num; omega)

/-- Exact `\mathsf{GASP}_r` precomputation counts at `(3, 4, 4)`: `(23, 24, 25)`. -/
theorem gaspPrecompServers_3_4_4 : gaspPrecompServers 3 4 4 1 = 23 ∧
    gaspPrecompServers 3 4 4 2 = 24 ∧ gaspPrecompServers 3 4 4 3 = 25 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [gaspPrecompServers_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] <;>
    decide

/-- At `L = 2`, `(4, 2, 4)` $\mathsf{GRASP}$ uses `17` servers while `\mathsf{GASP}_4` uses `16`. -/
theorem grasp4L4_L2_worse :
    precompServerCount (grasp4L4AlphaI 2) (grasp4L4AlphaR 2)
      (grasp4L4BetaI 2) (grasp4L4BetaR 2) = 17 ∧ gaspPrecompServers 4 2 4 4 = 16 :=
  ⟨grasp4L4_precompServerCount (le_refl 2), by
    rw [gaspPrecompServers_eq (by omega) (by omega) (by omega) (by omega) (le_refl 4) (le_refl 4)]
    decide⟩

/-- For `L ≥ 3`, `(4, L, 4)` $\mathsf{GRASP}$ (`5L + 7`) beats every `\mathsf{GASP}_r` in both
orientations. -/
theorem grasp4L4_beats_gasp {L : ℕ} (hL : 3 ≤ L) :
    (∀ r, 1 ≤ r → r ≤ 4 → 5 * L + 7 < gaspPrecompServers 4 L 4 r) ∧
    (∀ r, 1 ≤ r → r ≤ min L 4 → 5 * L + 7 < gaspPrecompServers L 4 4 r) := by
  rcases gaspPrecompServers_4_L_4 hL with ⟨h41, h42, h43, h44⟩
  refine ⟨fun r hr1 hr4 ↦ by interval_cases r <;> omega, fun r hr1 hrm ↦ ?_⟩
  by_cases hL3 : L = 3
  · subst hL3; rcases gaspPrecompServers_3_4_4 with ⟨h31, h32, h33⟩
    have : r ≤ 3 := (by omega); interval_cases r <;> omega
  · rcases gaspPrecompServers_L_4_4 (by omega : 4 ≤ L) with ⟨hL1, hL2, hL3', hL4'⟩
    have : r ≤ 4 := (by omega); interval_cases r <;> omega

/-! ### Section 6 Definitions & Section 5.2 (`thm:4L4Npre`): Admissible Tables and Converse -/

/-- Admissible integer precomputation degree table (`|A + B| = K * L`, `(A + B) ∩ E = ∅`). -/
def IsAdmissibleTable (K L T : ℕ) (A B R S : Finset ℤ) : Prop :=
  A.card = K ∧ B.card = L ∧ R.card = T ∧ S.card = T ∧
    (A + B).card = K * L ∧ Disjoint (A + B) ((A + S) ∪ (R + B))
theorem isAdmissibleTable_def (K L T : ℕ) (A B R S : Finset ℤ) :
    IsAdmissibleTable K L T A B R S = (A.card = K ∧ B.card = L ∧ R.card = T ∧ S.card = T ∧
      (A + B).card = K * L ∧ Disjoint (A + B) ((A + S) ∪ (R + B))) := by
  unfold IsAdmissibleTable; rfl
@[simp] theorem isAdmissibleTable_iff {K L T : ℕ} {A B R S : Finset ℤ} :
    IsAdmissibleTable K L T A B R S ↔ A.card = K ∧ B.card = L ∧ R.card = T ∧ S.card = T ∧
      (A + B).card = K * L ∧ Disjoint (A + B) ((A + S) ∪ (R + B)) := by
  unfold IsAdmissibleTable; exact Iff.rfl

/-- Active server count `|(A + B) ∪ (A + S) ∪ (R + B)|` of an integer degree table. -/
def admissiblePrecompServers (A B R S : Finset ℤ) : ℕ := ((A + B) ∪ ((A + S) ∪ (R + B))).card
theorem admissiblePrecompServers_def (A B R S : Finset ℤ) :
    admissiblePrecompServers A B R S = ((A + B) ∪ ((A + S) ∪ (R + B))).card := by
  unfold admissiblePrecompServers; rfl
theorem admissiblePrecompServers_eq_of_isAdmissibleTable {K L T : ℕ} {A B R S : Finset ℤ}
    (h : IsAdmissibleTable K L T A B R S) :
    admissiblePrecompServers A B R S = K * L + ((A + S) ∪ (R + B)).card := by
  rcases isAdmissibleTable_iff.mp h with ⟨_, _, _, _, hAB, hdisj⟩
  rw [admissiblePrecompServers_def, Finset.card_union_of_disjoint hdisj, hAB]

theorem isValidPrecompDegreeTable_of_isAdmissibleTable {K L T : ℕ} {A B R S : Finset ℤ}
    (h : IsAdmissibleTable K L T A B R S) :
    IsValidPrecompDegreeTable (finsetMap (isAdmissibleTable_iff.mp h).1)
      (finsetMap (isAdmissibleTable_iff.mp h).2.2.1) (finsetMap (isAdmissibleTable_iff.mp h).2.1)
      (finsetMap (isAdmissibleTable_iff.mp h).2.2.2.1) ∧
    precompServerCount (finsetMap (isAdmissibleTable_iff.mp h).1)
      (finsetMap (isAdmissibleTable_iff.mp h).2.2.1) (finsetMap (isAdmissibleTable_iff.mp h).2.1)
      (finsetMap (isAdmissibleTable_iff.mp h).2.2.2.1) = admissiblePrecompServers A B R S := by
  rcases isAdmissibleTable_iff.mp h with ⟨hA, hB, hR, hS, hAB, hdisj⟩
  refine ⟨⟨redBlock_inj_of_card_add_eq hA hB hAB, ?_, finsetMap_injective hR,
    finsetMap_injective hS⟩, ?_⟩ <;>
    simp only [precompServerCount_def, activeTableSet_def, redBlockSet_eq, blueBlockSet_eq,
      greenBlockSet_eq, image_finsetMap, admissiblePrecompServers_def, Finset.union_assoc, hdisj]

theorem isAdmissibleTable_of_isValidPrecompDegreeTable {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    IsAdmissibleTable K L T (Finset.univ.image αI) (Finset.univ.image βI)
        (Finset.univ.image αR) (Finset.univ.image βR) ∧
      admissiblePrecompServers (Finset.univ.image αI) (Finset.univ.image βI)
          (Finset.univ.image αR) (Finset.univ.image βR) = precompServerCount αI αR βI βR := by
  rcases isValidPrecompDegreeTable_iff.mp hvalid with ⟨hinj, hdisj, hinjR, hinjS⟩
  have hlr := injective_left_right_of_redBlock_injective hK hL hinj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hlr.1, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hlr.2, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hinjR, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hinjS, Finset.card_univ, Fintype.card_fin]
  · rw [← redBlockSet_eq]; exact card_redBlockSet_eq hinj
  · rw [← redBlockSet_eq, ← blueBlockSet_eq, ← greenBlockSet_eq]; exact hdisj
  · rw [admissiblePrecompServers_def, precompServerCount_def, activeTableSet_def,
      redBlockSet_eq, blueBlockSet_eq, greenBlockSet_eq, Finset.union_assoc]

private lemma card_prod_le_sum_inter_add (X Y E : Finset ℤ) {k : ℕ} (hk : X.card = k) :
    X.card * Y.card ≤ (∑ z ∈ (X + Y) ∩ E, ((X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)).card) +
      k * ((X + Y) \ E).card := by
  have hle (z : ℤ) : ((X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)).card ≤ k := by
    let F := (X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)
    rw [← Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂; exact Prod.ext hfst (by omega) :
      Set.InjOn Prod.fst (F : Set (ℤ × ℤ)))]
    exact (Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).trans_eq hk
  have hsum : X.card * Y.card =
      ∑ z ∈ X + Y, ((X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)).card := by
    conv_lhs =>
      rw [← Finset.card_product, show X ×ˢ Y = (X + Y).biUnion
          (fun z ↦ (X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)) from by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_add]
        exact ⟨fun hp ↦ ⟨p.1 + p.2, ⟨p.1, hp.1, p.2, hp.2, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩,
        Finset.card_biUnion fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
          simp only [Finset.mem_filter] at hp₁ hp₂; exact hne (by omega)]
  have h1 : X.card * Y.card =
      (∑ z ∈ (X + Y) ∩ E, ((X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)).card) +
        ∑ z ∈ (X + Y) \ E, ((X ×ˢ Y).filter (fun p ↦ p.1 + p.2 = z)).card := by
    rw [hsum]; conv_lhs =>
      rw [show X + Y = ((X + Y) ∩ E) ∪ ((X + Y) \ E) from by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; exact h2.2 h1.2)
  have h2 := (Finset.sum_le_sum fun z (_ : z ∈ (X + Y) \ E) ↦ hle z).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
  omega

/-- Theorem 8 (`thm:4L4Npre`) for admissible tables: `5 * L + 5 ≤ admissiblePrecompServers` for
`3 ≤ L`. -/
theorem grasp4L4_lowerBound_admissible {L : ℕ} (hL : 3 ≤ L) {A B R S : Finset ℤ}
    (hadm : IsAdmissibleTable 4 L 4 A B R S) : 5 * L + 5 ≤ admissiblePrecompServers A B R S := by
  have hL1 : 1 ≤ L := by omega
  rcases isAdmissibleTable_iff.mp hadm with ⟨hA, hB, hR, hS, hAB, hdisj⟩
  rw [admissiblePrecompServers_eq_of_isAdmissibleTable
    (isAdmissibleTable_iff.mpr ⟨hA, hB, hR, hS, hAB, hdisj⟩), Finset.union_comm]
  set C := R + B; set E := A + S; set q := (C ∪ E).card
  change 5 * L + 5 ≤ 4 * L + q; by_contra hlt; have hq_le : q ≤ L + 4 := by omega
  have hC_ge : L + 3 ≤ C.card := by
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have h := card_add_ge_of_nonempty hRne hBne; change R.card + B.card - 1 ≤ C.card at h
    rw [hR, hB] at h; omega
  have hE_ge : 7 ≤ E.card := by
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h := card_add_ge_of_nonempty hAne hSne; change A.card + S.card - 1 ≤ E.card at h
    rw [hA, hS] at h; omega
  set I := C ∩ E; set i := I.card; set x := (C \ E).card; set y := (E \ C).card
  have hx_eq : x + i = C.card := Finset.card_sdiff_add_card_inter C E
  have hy_eq : y + i = E.card := by
    dsimp [y, i, I]; rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter E C
  have hq_eq : C.card + E.card = q + i := (Finset.card_union_add_card_inter C E).symm
  have hi_ge : 6 ≤ i := by omega
  let c : ℤ → ℕ := fun z ↦ ((R ×ˢ B).filter (fun p ↦ p.1 + p.2 = z)).card
  let e : ℤ → ℕ := fun z ↦ ((A ×ˢ S).filter (fun p ↦ p.1 + p.2 = z)).card
  have hc_I : 4 * L ≤ (∑ z ∈ I, c z) + 4 * x := by
    simpa [C, I, x, c, hR, hB] using card_prod_le_sum_inter_add R B E hR
  have he_I : 16 ≤ (∑ z ∈ I, e z) + 4 * y := by
    simpa [E, I, y, e, hA, hS, Finset.inter_comm E C] using card_prod_le_sum_inter_add A S C hA
  have hce_sum : ∑ z ∈ I, c z * e z ≤ 16 := by
    set W := ((R ×ˢ B) ×ˢ (A ×ˢ S)).filter (fun w ↦ w.1.1 + w.1.2 = w.2.1 + w.2.2)
    have hW_card : ∑ z ∈ I, c z * e z = W.card := by
      rw [show W = I.biUnion (fun z ↦ ((R ×ˢ B).filter (fun p ↦ p.1 + p.2 = z)) ×ˢ
          ((A ×ˢ S).filter (fun p ↦ p.1 + p.2 = z))) from by
        ext ⟨p, q⟩; simp only [W, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, I, C,
          E, Finset.mem_inter, Finset.mem_add]
        exact ⟨fun ⟨⟨hp, hq⟩, hpq⟩ ↦ ⟨p.1 + p.2, ⟨⟨p.1, hp.1, p.2, hp.2, rfl⟩,
          ⟨q.1, hq.1, q.2, hq.2, hpq.symm⟩⟩, ⟨⟨hp, rfl⟩, ⟨hq, hpq.symm⟩⟩⟩,
          fun ⟨_, _, ⟨⟨hp, hpz⟩, ⟨hq, hqz⟩⟩⟩ ↦ ⟨⟨hp, hq⟩, hpz.trans hqz.symm⟩⟩,
        Finset.card_biUnion fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun ⟨p, q⟩ h₁ h₂ ↦ by
          simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂; exact hne (by omega)]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.card_product _ _).symm
    have hinj_add := injOn_add_of_card_eq hA hB hAB
    have hinj_W : Set.InjOn (fun w : (ℤ × ℤ) × (ℤ × ℤ) ↦ (w.1.1, w.2.2)) (↑W) := by
      intro ⟨⟨r₁, b₁⟩, ⟨a₁, s₁⟩⟩ h₁ ⟨⟨r₂, b₂⟩, ⟨a₂, s₂⟩⟩ h₂ hEq
      simp only [Finset.mem_coe, W, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      have hr : r₁ = r₂ := (Prod.mk.inj hEq).1; have hs : s₁ = s₂ := (Prod.mk.inj hEq).2
      have hab := hinj_add (show (a₁, b₂) ∈ ↑(A ×ˢ B) from by simp [h₁.1.2.1, h₂.1.1.2])
        (show (a₂, b₁) ∈ ↑(A ×ˢ B) from by simp [h₂.1.2.1, h₁.1.1.2]) (by dsimp only; omega)
      exact Prod.ext (Prod.ext hr (Prod.mk.inj hab).2.symm) (Prod.ext (Prod.mk.inj hab).1 hs)
    have hsub_W : W.image (fun w ↦ (w.1.1, w.2.2)) ⊆ R ×ˢ S := fun ⟨r, s⟩ hrs ↦ by
      rcases Finset.mem_image.mp hrs with ⟨⟨⟨r', _⟩, ⟨_, s'⟩⟩, hw, hEq⟩
      simp only [W, Finset.mem_filter, Finset.mem_product] at hw
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact Finset.mem_product.mpr ⟨hw.1.1.1, hw.1.2.2⟩
    rw [hW_card, ← Finset.card_image_of_injOn hinj_W]
    exact (Finset.card_le_card hsub_W).trans_eq (by rw [Finset.card_product, hR, hS])
  have hsum_ineq : (∑ z ∈ I, c z) + ∑ z ∈ I, e z ≤ (∑ z ∈ I, c z * e z) + i := by
    rw [← Finset.sum_add_distrib]
    calc ∑ z ∈ I, (c z + e z) ≤ ∑ z ∈ I, (c z * e z + 1) := Finset.sum_le_sum fun z hz ↦ by
          simp only [I, Finset.mem_inter, C, E, Finset.mem_add] at hz
          rcases hz with ⟨⟨r, hr, b, hb, hrb⟩, ⟨a, ha, s, hs, has⟩⟩
          have hc1 : 1 ≤ c z := Finset.card_pos.mpr ⟨(r, b),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hb⟩, hrb⟩⟩
          have he1 : 1 ≤ e z := Finset.card_pos.mpr ⟨(a, s),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hs⟩, has⟩⟩
          nlinarith
      _ = (∑ z ∈ I, c z * e z) + i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Theorem 8 (`thm:4L4Npre`): every valid `(4, L, 4)` precomputation degree table with `3 ≤ L`
requires at least `5 * L + 5` servers with precomputation. -/
theorem grasp4L4_lowerBound {L : ℕ} (hL : 3 ≤ L)
    {αI : Fin 4 → ℤ} {αR : Fin 4 → ℤ} {βI : Fin L → ℤ} {βR : Fin 4 → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    5 * L + 5 ≤ precompServerCount αI αR βI βR := by
  have ⟨hadm, hcount⟩ := isAdmissibleTable_of_isValidPrecompDegreeTable (by omega) (by omega) hvalid
  rw [← hcount]; exact grasp4L4_lowerBound_admissible hL hadm

end Papers.arxiv_2405_06121
