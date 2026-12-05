module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.ApparentDistance
public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 3 (Part 3): Univariate and Bivariate BCH Codes and Example 3.8

This module formalizes Definition 3.7, the strong apparent
distance, dimension, and maximality properties of univariate and bivariate BCH codes, canonical
`Coding.bchDefiningSet` and `Coding.bchCode` bridges, and Example 3.8 from Section 3
(`\label{seccion distancia aparente}`, lines 204–221) of José Joaquín Bernal, Diana H.
Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying dimension of
cyclic codes"* (`arXiv:2402.04295v1`).

## Main declarations

* `Papers.arxiv_2402_04295.bchConsecSet1D`, `Papers.arxiv_2402_04295.bchDefiningSet1D`,
  `Papers.arxiv_2402_04295.bchCode1D`,
  `Papers.arxiv_2402_04295.le_strongApparentDistCode1D_bchCode1D`,
  `Papers.arxiv_2402_04295.bchDefiningSet1D_eq_bchDefiningSet`,
  `Papers.arxiv_2402_04295.toFinLinearCode1D_bchCode1D`.
* `Papers.arxiv_2402_04295.bchSlice2D`, `Papers.arxiv_2402_04295.bchConsecSet2D`,
  `Papers.arxiv_2402_04295.bchDefiningSet2D`, `Papers.arxiv_2402_04295.bchCode2D`,
  `Papers.arxiv_2402_04295.prod_le_strongApparentDistCode2D_bchCode2D`,
  `Papers.arxiv_2402_04295.multOrderMod`, `Papers.arxiv_2402_04295.le_finrank_bchCode2D`,
  `Papers.arxiv_2402_04295.bchCode2D_maximal`,
  `Papers.arxiv_2402_04295.finrank_le_finrank_bchCode2D`.
* `Papers.arxiv_2402_04295.example_3_8_C1`, `Papers.arxiv_2402_04295.example_3_8_C2`,
  `Papers.arxiv_2402_04295.example_3_8_codes`,
  `Papers.arxiv_2402_04295.exists_example_3_8_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Definition 3.7 (`\label{codigo bch multivariable}`, lines 206–214): bivariate BCH codes
    $B_q(\hat\alpha, \gamma, \delta, b)$.
  * Section 3 (lines 216–218): strong apparent distance lower bound
    $sd^*(B_q(\hat\alpha, \gamma, \delta, b)) \ge \prod_{k \in \gamma} \delta_k$, dimension lower
    bound (`\cite[Theorem 36]{BBCS2}`), and maximality (`\cite[Corollary 35]{BBCS2}`).
  * Example 3.8 (lines 219–221): explicit bivariate BCH codes $C_1, C_2$ in
    $\mathbb{F}_{2^2}(7, 9)$.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

section MultivariateBCHCodes

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

/-- The set $\{\overline{b}, \dots, \overline{b + \delta - 2}\} \subseteq \mathbb{Z}_r$ of
$\delta - 1$ consecutive integers modulo $r$ starting at $b$. -/
def bchConsecSet1D (r b δ : ℕ) : Finset (ZMod r) :=
  (Finset.range (δ - 1)).image (fun l : ℕ ↦ ((b + l : ℕ) : ZMod r))

theorem bchConsecSet1D_def (r b δ : ℕ) :
    bchConsecSet1D r b δ = (Finset.range (δ - 1)).image (fun l : ℕ ↦ ((b + l : ℕ) : ZMod r)) :=
  (rfl)

/-- The defining set $\bigcup_{l = 0}^{\delta - 2} C_q(\overline{b + l}) \subseteq \mathbb{Z}_r$ of
a univariate BCH code of designed distance $\delta$ starting at $b$. -/
noncomputable def bchDefiningSet1D (q r : ℕ) [NeZero r] (b δ : ℕ) : Finset (ZMod r) :=
  (bchConsecSet1D r b δ).biUnion (qOrbit1D q)

theorem bchDefiningSet1D_def (q r : ℕ) [NeZero r] (b δ : ℕ) :
    bchDefiningSet1D q r b δ = (bchConsecSet1D r b δ).biUnion (qOrbit1D q) := (rfl)

theorem bchConsecSet1D_subset_bchDefiningSet1D [NeZero r] (q b δ : ℕ) :
    bchConsecSet1D r b δ ⊆ bchDefiningSet1D q r b δ :=
  fun a ha ↦ Finset.mem_biUnion.mpr ⟨a, ha, self_mem_qOrbit1D q a⟩

theorem isQOrbitClosed1D_bchDefiningSet1D [NeZero r] (q b δ : ℕ) :
    IsQOrbitClosed1D q (bchDefiningSet1D q r b δ) := by
  rw [isQOrbitClosed1D_iff_mul_mem]; intro a ha
  rw [bchDefiningSet1D_def, Finset.mem_biUnion] at ha ⊢
  rcases ha with ⟨c, hc, hac⟩; rcases mem_qOrbit1D_iff.mp hac with ⟨i, rfl⟩
  exact ⟨c, hc, mem_qOrbit1D_iff.mpr ⟨i + 1, by rw [pow_succ, ← mul_assoc]⟩⟩

variable (F r) in
/-- Univariate BCH code $B_q(\alpha, \delta, b)$ in $\mathbb{F}_q(r)$ of designed distance $\delta$
and starting exponent $b$ with respect to $\alpha \in U_r$. -/
noncomputable def bchCode1D [NeZero r] (α : L) (b δ : ℕ) : CyclicIdealCode F r :=
  codeOfDefiningSet1D F α (bchDefiningSet1D (Fintype.card F) r b δ)

variable (F r) in
theorem bchCode1D_def [NeZero r] (α : L) (b δ : ℕ) :
    bchCode1D F r α b δ = codeOfDefiningSet1D F α (bchDefiningSet1D (Fintype.card F) r b δ) :=
  (rfl)

/-- If $B_q(\alpha, \delta, b) \ne 0$, then $sd_\alpha^*(B_q(\alpha, \delta, b)) \ge \delta$,
$sd^*(B_q(\alpha, \delta, b)) \ge \delta$, and $d(B_q(\alpha, \delta, b)) \ge \delta$. -/
theorem le_strongApparentDistCode1D_bchCode1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {b δ : ℕ} (hne : bchDefiningSet1D (Fintype.card F) r b δ ≠ Finset.univ) :
    δ ≤ strongApparentDistCodeAt1D α (bchCode1D F r α b δ) ∧
      δ ≤ strongApparentDistCode1D L (bchCode1D F r α b δ) ∧
      δ ≤ minDist1D (bchCode1D F r α b δ) := by
  have hD := isQOrbitClosed1D_bchDefiningSet1D (r := r) (Fintype.card F) b δ
  have hdef : definingSet1D α (bchCode1D F r α b δ) = bchDefiningSet1D (Fintype.card F) r b δ :=
    definingSet1D_codeOfDefiningSet1D hα hcop hD
  have h1 : δ ≤ strongApparentDistCodeAt1D α (bchCode1D F r α b δ) := by
    rcases eq_or_ne δ 0 with rfl | hδ0
    · exact Nat.zero_le _
    · rw [strongApparentDistCodeAt1D_eq_minStrongApparentDist hα hcop, hdef,
        minStrongApparentDistVec1D_def]
      have hmem : strongApparentDistVec
          (affordedVector1D ℕ (bchDefiningSet1D (Fintype.card F) r b δ)) ∈
          (fun D' : Finset (ZMod r) ↦ strongApparentDistVec (affordedVector1D ℕ D')) ''
          {D' : Finset (ZMod r) | IsQOrbitClosed1D (Fintype.card F) D' ∧
            bchDefiningSet1D (Fintype.card F) r b δ ⊆ D' ∧ D' ≠ Finset.univ} :=
        ⟨_, ⟨hD, Finset.Subset.refl _, hne⟩, rfl⟩
      rw [le_csInf_iff' ⟨_, hmem⟩]; rintro _ ⟨D', ⟨_, hsub, hne'⟩, rfl⟩; dsimp only
      have hv' : affordedVector1D ℕ D' ≠ 0 := by
        intro h0; apply hne'; ext a; simp only [Finset.mem_univ, iff_true]
        have ha := congr_fun h0 a; rw [affordedVector1D_apply, Pi.zero_apply] at ha
        by_contra hnot; simp [hnot] at ha
      have hlen : δ - 1 ≤ consecZeroLen1D (affordedVector1D ℕ D') (b : ZMod r) := by
        refine le_consecZeroLen1D_of_forall_lt hv' fun l hl ↦ ?_
        rw [affordedVector1D_apply]
        have hmem_consec : ((b : ZMod r) + (l : ZMod r)) ∈ bchConsecSet1D r b δ :=
          Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, by push_cast; rfl⟩
        have hmemD' : ((b : ZMod r) + (l : ZMod r)) ∈ D' :=
          hsub (bchConsecSet1D_subset_bchDefiningSet1D _ b δ hmem_consec)
        simp [hmemD']
      have hle := consecZeroLen1D_add_one_le_strongApparentDistVec hv' (b : ZMod r); omega
  have h2 := le_trans h1 (strongApparentDistCodeAt1D_le_strongApparentDistCode1D hα)
  exact ⟨h1, h2, le_trans h2 (strongApparentDistCode1D_le_minDist1D hcop _)⟩

/-- The hypercolumn slice $I(k, c) = \{\mathbf{i} \in I \mid \mathbf{i}(k) = c\}$ of
$I = \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ (Definition 3.7, line 209). -/
def bchSlice2D (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] (k : Fin 2) (m : ℕ) :
    Finset (ZMod r₁ × ZMod r₂) :=
  if k = 0 then Finset.univ.image (fun j : ZMod r₂ ↦ ((m : ZMod r₁), j))
  else Finset.univ.image (fun i : ZMod r₁ ↦ (i, (m : ZMod r₂)))

theorem bchSlice2D_def (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] (k : Fin 2) (m : ℕ) :
    bchSlice2D r₁ r₂ k m =
      if k = 0 then Finset.univ.image (fun j : ZMod r₂ ↦ ((m : ZMod r₁), j))
      else Finset.univ.image (fun i : ZMod r₁ ↦ (i, (m : ZMod r₂))) := (rfl)

@[simp] theorem mem_bchSlice2D_zero [NeZero r₁] [NeZero r₂] {m : ℕ} {p : ZMod r₁ × ZMod r₂} :
    p ∈ bchSlice2D r₁ r₂ 0 m ↔ p.1 = (m : ZMod r₁) := by
  rcases p with ⟨i, j⟩; simp [bchSlice2D_def, eq_comm]

@[simp] theorem mem_bchSlice2D_one [NeZero r₁] [NeZero r₂] {m : ℕ} {p : ZMod r₁ × ZMod r₂} :
    p ∈ bchSlice2D r₁ r₂ 1 m ↔ p.2 = (m : ZMod r₂) := by
  rcases p with ⟨i, j⟩; simp [bchSlice2D_def, eq_comm]

@[simp] theorem card_bchSlice2D_zero [NeZero r₁] [NeZero r₂] (m : ℕ) :
    (bchSlice2D r₁ r₂ 0 m).card = r₂ := by
  rw [bchSlice2D_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ, ZMod.card]

@[simp] theorem card_bchSlice2D_one [NeZero r₁] [NeZero r₂] (m : ℕ) :
    (bchSlice2D r₁ r₂ 1 m).card = r₁ := by
  rw [bchSlice2D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ, ZMod.card]

/-- The union of consecutive hypercolumn slices
$\bigcup_{k \in \gamma} \bigcup_{l = 0}^{\delta_k - 2} I(k, \overline{b_k + l})$
(Definition 3.7, lines 208–218). -/
def bchConsecSet2D (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) : Finset (ZMod r₁ × ZMod r₂) :=
  γ.biUnion fun k ↦ (Finset.range (δ k - 1)).biUnion fun l ↦ bchSlice2D r₁ r₂ k (b k + l)

theorem bchConsecSet2D_def (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    bchConsecSet2D r₁ r₂ γ δ b =
      γ.biUnion fun k ↦ (Finset.range (δ k - 1)).biUnion fun l ↦ bchSlice2D r₁ r₂ k (b k + l) :=
  (rfl)

/-- The defining set of a bivariate BCH code (Definition 3.7,
lines 206–214). -/
noncomputable def bchDefiningSet2D (q r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) : Finset (ZMod r₁ × ZMod r₂) :=
  (bchConsecSet2D r₁ r₂ γ δ b).biUnion (qOrbit2D q)

theorem bchDefiningSet2D_def (q r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    bchDefiningSet2D q r₁ r₂ γ δ b = (bchConsecSet2D r₁ r₂ γ δ b).biUnion (qOrbit2D q) := (rfl)

theorem bchConsecSet2D_subset_bchDefiningSet2D [NeZero r₁] [NeZero r₂]
    (q : ℕ) (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    bchConsecSet2D r₁ r₂ γ δ b ⊆ bchDefiningSet2D q r₁ r₂ γ δ b :=
  fun p hp ↦ Finset.mem_biUnion.mpr ⟨p, hp, self_mem_qOrbit2D q p⟩

theorem isQOrbitClosed2D_bchDefiningSet2D [NeZero r₁] [NeZero r₂]
    (q : ℕ) (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    IsQOrbitClosed2D q (bchDefiningSet2D q r₁ r₂ γ δ b) := by
  rw [isQOrbitClosed2D_iff_mul_mem]; intro p hp
  rw [bchDefiningSet2D_def, Finset.mem_biUnion] at hp ⊢
  rcases hp with ⟨c, hc, hpc⟩; rcases mem_qOrbit2D_iff.mp hpc with ⟨i, rfl⟩
  exact ⟨c, hc, mem_qOrbit2D_iff.mpr ⟨i + 1, by simp [pow_succ, mul_assoc]⟩⟩

variable (F r₁ r₂) in
/-- Bivariate BCH code $B_q(\hat\alpha, \gamma, \delta, b)$ in $\mathbb{F}_q(r_1, r_2)$ of
designed distance $\delta$ with respect to $\hat\alpha \in U$
(Definition 3.7, lines 206–214). -/
noncomputable def bchCode2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) : AbelianCode F r₁ r₂ :=
  codeOfDefiningSet2D F αp (bchDefiningSet2D (Fintype.card F) r₁ r₂ γ δ b)

variable (F r₁ r₂) in
theorem bchCode2D_def [NeZero r₁] [NeZero r₂] (αp : L × L)
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    bchCode2D F r₁ r₂ αp γ δ b =
      codeOfDefiningSet2D F αp (bchDefiningSet2D (Fintype.card F) r₁ r₂ γ δ b) := (rfl)

/-- **Strong apparent distance lower bound for bivariate BCH codes
(`\cite[Theorem 30]{BBCS2}`, Section 3, line 216)**:
if $B_q(\hat\alpha, \gamma, \delta, b) \ne 0$, then
$sd^*(B_q(\hat\alpha, \gamma, \delta, b)) \ge \prod_{k \in \gamma} \delta_k$. -/
theorem prod_le_strongApparentDistCode2D_bchCode2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {γ : Finset (Fin 2)} {δ b : Fin 2 → ℕ}
    (hD_ne : bchDefiningSet2D (Fintype.card F) r₁ r₂ γ δ b ≠ Finset.univ) :
    (∏ k ∈ γ, δ k) ≤ strongApparentDistCodeAt2D αp (bchCode2D F r₁ r₂ αp γ δ b) ∧
      (∏ k ∈ γ, δ k) ≤ strongApparentDistCode2D L (bchCode2D F r₁ r₂ αp γ δ b) ∧
      (∏ k ∈ γ, δ k) ≤ minDist2D (bchCode2D F r₁ r₂ αp γ δ b) := by
  set D := bchDefiningSet2D (Fintype.card F) r₁ r₂ γ δ b
  have hD := isQOrbitClosed2D_bchDefiningSet2D (r₁ := r₁) (r₂ := r₂) (Fintype.card F) γ δ b
  have hdef : definingSet2D αp (bchCode2D F r₁ r₂ αp γ δ b) = D :=
    definingSet2D_codeOfDefiningSet2D hα hcop₁ hcop₂ hD
  have h1 : (∏ k ∈ γ, δ k) ≤ strongApparentDistCodeAt2D αp (bchCode2D F r₁ r₂ αp γ δ b) := by
    rw [strongApparentDistCodeAt2D_eq_minStrongApparentDist hα hcop₁ hcop₂, hdef,
      minStrongApparentDistMatrix2D_def]
    have hmem : strongApparentDistMatrix2D (affordedMatrix2D ℕ D) ∈
        (fun D' : Finset (ZMod r₁ × ZMod r₂) ↦
          strongApparentDistMatrix2D (affordedMatrix2D ℕ D')) ''
        {D' : Finset (ZMod r₁ × ZMod r₂) |
          IsQOrbitClosed2D (Fintype.card F) D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ} :=
      ⟨D, ⟨hD, Finset.Subset.refl D, hD_ne⟩, rfl⟩
    rw [le_csInf_iff' ⟨_, hmem⟩]; rintro _ ⟨D', ⟨_, hsub, hne'⟩, rfl⟩; dsimp only
    let P := affordedMatrix2D ℕ D'
    have hP : P ≠ 0 := fun h0 ↦ hne' <| Finset.ext fun p ↦ by
      simp only [Finset.mem_univ, iff_true]
      have hp := congr_fun h0 p; simp only [P, affordedMatrix2D_apply, Pi.zero_apply] at hp
      by_contra hnot; simp [hnot] at hp
    have hrowP : matrixRow P ≠ 0 := fun h0 ↦ hP <| _root_.funext fun ⟨i, j⟩ ↦ by
      simpa [matrixRow_apply] using congr_fun (congr_fun h0 i) j
    have hcolP : matrixCol P ≠ 0 := fun h0 ↦ hP <| _root_.funext fun ⟨i, j⟩ ↦ by
      simpa [matrixCol_apply] using congr_fun (congr_fun h0 j) i
    have hsub_consec := Finset.Subset.trans (bchConsecSet2D_subset_bchDefiningSet2D _ γ δ b) hsub
    have h0_zero : (0 : Fin 2) ∈ γ → δ 0 ≤ maxConsecZeroRow2D P + 1 := fun h0γ ↦ by
      rcases eq_or_ne (δ 0) 0 with h0 | h0; · omega
      · have hle : δ 0 - 1 ≤ consecZeroRowLen2D P (b 0 : ZMod r₁) := by
          rw [consecZeroRowLen2D_def]
          refine le_consecZeroLen1D_of_forall_lt hrowP fun l hl ↦ _root_.funext fun j ↦ ?_
          simp only [P, matrixRow_apply, Pi.zero_apply, affordedMatrix2D_apply]
          have hmem_c : ((b 0 : ZMod r₁) + (l : ZMod r₁), j) ∈ bchConsecSet2D r₁ r₂ γ δ b := by
            rw [bchConsecSet2D_def, Finset.mem_biUnion]
            refine ⟨0, h0γ, Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, ?_⟩⟩
            rw [mem_bchSlice2D_zero]; push_cast; rfl
          simp [hsub_consec hmem_c]
        have hsup : consecZeroRowLen2D P (b 0 : ZMod r₁) ≤ maxConsecZeroRow2D P := by
          rw [maxConsecZeroRow2D_def]
          exact Finset.le_sup (f := fun i : ZMod r₁ ↦ consecZeroRowLen2D P i) (Finset.mem_univ _)
        omega
    have h1_zero : (1 : Fin 2) ∈ γ → δ 1 ≤ maxConsecZeroCol2D P + 1 := fun h1γ ↦ by
      rcases eq_or_ne (δ 1) 0 with h0 | h0; · omega
      · have hle : δ 1 - 1 ≤ consecZeroColLen2D P (b 1 : ZMod r₂) := by
          rw [consecZeroColLen2D_def]
          refine le_consecZeroLen1D_of_forall_lt hcolP fun l hl ↦ _root_.funext fun i ↦ ?_
          simp only [P, matrixCol_apply, Pi.zero_apply, affordedMatrix2D_apply]
          have hmem_c : (i, (b 1 : ZMod r₂) + (l : ZMod r₂)) ∈ bchConsecSet2D r₁ r₂ γ δ b := by
            rw [bchConsecSet2D_def, Finset.mem_biUnion]
            refine ⟨1, h1γ, Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, ?_⟩⟩
            rw [mem_bchSlice2D_one]; push_cast; rfl
          simp [hsub_consec hmem_c]
        have hsup : consecZeroColLen2D P (b 1 : ZMod r₂) ≤ maxConsecZeroCol2D P := by
          rw [maxConsecZeroCol2D_def]
          exact Finset.le_sup (f := fun j : ZMod r₂ ↦ consecZeroColLen2D P j) (Finset.mem_univ _)
        omega
    have h1_eps : (1 : Fin 2) ∈ γ → δ 1 ≤ epsMatrixRow2D P := fun h1γ ↦ by
      have hex : ∃ p : ZMod r₁ × ZMod r₂, P p ≠ 0 := by
        by_contra h; push Not at h; exact hP (_root_.funext h)
      rcases hex with ⟨⟨i₀, j₀⟩, hij⟩
      have hrow_ne : matrixRow P i₀ ≠ 0 := fun h0 ↦ hij <| by
        simpa [matrixRow_apply] using congr_fun h0 j₀
      rcases eq_or_ne (δ 1) 0 with h0 | h0; · omega
      · have hle : δ 1 - 1 ≤ consecZeroLen1D (matrixRow P i₀) (b 1 : ZMod r₂) := by
          refine le_consecZeroLen1D_of_forall_lt hrow_ne fun l hl ↦ ?_
          simp only [P, matrixRow_apply, affordedMatrix2D_apply]
          have hmem_c : (i₀, (b 1 : ZMod r₂) + (l : ZMod r₂)) ∈ bchConsecSet2D r₁ r₂ γ δ b := by
            rw [bchConsecSet2D_def, Finset.mem_biUnion]
            refine ⟨1, h1γ, Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, ?_⟩⟩
            rw [mem_bchSlice2D_one]; push_cast; rfl
          simp [hsub_consec hmem_c]
        have hsd := consecZeroLen1D_add_one_le_strongApparentDistVec hrow_ne (b 1 : ZMod r₂)
        have hsup : strongApparentDistVec (matrixRow P i₀) ≤ epsMatrixRow2D P := by
          rw [epsMatrixRow2D_def]
          exact Finset.le_sup (f := fun i : ZMod r₁ ↦ strongApparentDistVec (matrixRow P i))
            (Finset.mem_univ i₀)
        omega
    by_cases h0γ : (0 : Fin 2) ∈ γ <;> by_cases h1γ : (1 : Fin 2) ∈ γ
    · have hγ : γ = {0, 1} := by ext k; fin_cases k <;> simp [h0γ, h1γ]
      rw [hγ, Finset.prod_pair (by decide), mul_comm, strongApparentDistMatrix2D_def]
      refine le_trans ?_ (le_max_left _ _)
      rw [strongApparentDistMatrixVar1_def]
      exact Nat.mul_le_mul (h1_eps h1γ) (h0_zero h0γ)
    · have hγ : γ = {0} := by ext k; fin_cases k <;> simp [h0γ, h1γ]
      rw [hγ, Finset.prod_singleton, strongApparentDistMatrix2D_def]
      refine le_trans ?_ (le_max_left _ _)
      rw [strongApparentDistMatrixVar1_def]
      simpa using Nat.mul_le_mul (one_le_epsMatrixRow2D_of_ne_zero hP) (h0_zero h0γ)
    · have hγ : γ = {1} := by ext k; fin_cases k <;> simp [h0γ, h1γ]
      rw [hγ, Finset.prod_singleton, strongApparentDistMatrix2D_def]
      refine le_trans ?_ (le_max_right _ _)
      rw [strongApparentDistMatrixVar2_def]
      simpa using Nat.mul_le_mul (one_le_epsMatrixCol2D_of_ne_zero hP) (h1_zero h1γ)
    · have hγ : γ = ∅ := by ext k; fin_cases k <;> simp [h0γ, h1γ]
      rw [hγ, Finset.prod_empty, strongApparentDistMatrix2D_def]
      refine le_trans ?_ (le_max_left _ _)
      rw [strongApparentDistMatrixVar1_def]
      simpa using Nat.mul_le_mul (one_le_epsMatrixRow2D_of_ne_zero hP)
        (Nat.le_add_left 1 (maxConsecZeroRow2D P))
  have h2 := le_trans h1 (strongApparentDistCodeAt2D_le_strongApparentDistCode2D hα)
  exact ⟨h1, h2, le_trans h2 (strongApparentDistCode2D_le_minDist2D hcop₁ hcop₂ _)⟩

theorem qOrbit2D_eq_image_range [NeZero r₁] [NeZero r₂] {q m : ℕ} (hm : 0 < m)
    (h₁ : (q : ZMod r₁) ^ m = 1) (h₂ : (q : ZMod r₂) ^ m = 1) (p : ZMod r₁ × ZMod r₂) :
    qOrbit2D q p =
      (Finset.range m).image (fun i : ℕ ↦ (p.1 * (q : ZMod r₁) ^ i, p.2 * (q : ZMod r₂) ^ i)) := by
  ext x; rw [mem_qOrbit2D_iff, Finset.mem_image]; constructor
  · rintro ⟨i, rfl⟩; refine ⟨i % m, Finset.mem_range.mpr (Nat.mod_lt i hm), ?_⟩
    have hdiv := (Nat.div_add_mod i m).symm
    have hq₁ : (q : ZMod r₁) ^ i = (q : ZMod r₁) ^ (i % m) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h₁, one_pow, one_mul]
    have hq₂ : (q : ZMod r₂) ^ i = (q : ZMod r₂) ^ (i % m) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h₂, one_pow, one_mul]
    rw [hq₁, hq₂]
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩

/-- The multiplicative order $\mathcal{O}_r(q)$ of $q$ modulo $r$ (Section 3, line 217). -/
noncomputable def multOrderMod (r q : ℕ) (hcop : Nat.Coprime r q) : ℕ :=
  orderOf (ZMod.unitOfCoprime q hcop.symm)

theorem multOrderMod_def (r q : ℕ) (hcop : Nat.Coprime r q) :
    multOrderMod r q hcop = orderOf (ZMod.unitOfCoprime q hcop.symm) := (rfl)

theorem card_qOrbit2D_le_lcm_multOrderMod [NeZero r₁] [NeZero r₂] {q : ℕ}
    (hcop₁ : Nat.Coprime r₁ q) (hcop₂ : Nat.Coprime r₂ q) (p : ZMod r₁ × ZMod r₂) :
    (qOrbit2D q p).card ≤ Nat.lcm (multOrderMod r₁ q hcop₁) (multOrderMod r₂ q hcop₂) := by
  let u₁ : (ZMod r₁)ˣ := ZMod.unitOfCoprime q hcop₁.symm
  let u₂ : (ZMod r₂)ˣ := ZMod.unitOfCoprime q hcop₂.symm
  set M := Nat.lcm (multOrderMod r₁ q hcop₁) (multOrderMod r₂ q hcop₂)
  have hM_pos : 0 < M := Nat.lcm_pos
    (by rw [multOrderMod_def]; exact (isOfFinOrder_of_finite u₁).orderOf_pos)
    (by rw [multOrderMod_def]; exact (isOfFinOrder_of_finite u₂).orderOf_pos)
  have hu₁ : u₁ ^ M = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (by rw [← multOrderMod_def r₁ q hcop₁]; exact Nat.dvd_lcm_left _ _)
  have hu₂ : u₂ ^ M = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (by rw [← multOrderMod_def r₂ q hcop₂]; exact Nat.dvd_lcm_right _ _)
  have hq₁ : (q : ZMod r₁) ^ M = 1 := by simpa [u₁] using congr_arg ((↑) : (ZMod r₁)ˣ → ZMod r₁) hu₁
  have hq₂ : (q : ZMod r₂) ^ M = 1 := by simpa [u₂] using congr_arg ((↑) : (ZMod r₂)ˣ → ZMod r₂) hu₂
  rw [qOrbit2D_eq_image_range hM_pos hq₁ hq₂ p]; exact le_trans Finset.card_image_le (by simp)

/-- **Dimension lower bound for bivariate BCH codes
(`\cite[Theorem 36]{BBCS2}`, Section 3, line 217)**:
$\dim_{\mathbb{F}_q} B_q(\hat\alpha, \gamma, \delta, b) \ge
r_1 r_2 - \mathrm{lcm}(\mathcal{O}_{r_1}(q), \mathcal{O}_{r_2}(q))
\sum_{k \in \gamma} (\delta_k - 1) r_{3 - k}$. -/
theorem le_finrank_bchCode2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    (γ : Finset (Fin 2)) (δ b : Fin 2 → ℕ) :
    r₁ * r₂ - Nat.lcm (multOrderMod r₁ (Fintype.card F) hcop₁)
      (multOrderMod r₂ (Fintype.card F) hcop₂) *
      (∑ k ∈ γ, (δ k - 1) * (if k = 0 then r₂ else r₁)) ≤
      Module.finrank F (bchCode2D F r₁ r₂ αp γ δ b) := by
  set q := Fintype.card F; set M := Nat.lcm (multOrderMod r₁ q hcop₁) (multOrderMod r₂ q hcop₂)
  have hfin := (finrank_abelianCode hα hcop₁ hcop₂ (bchCode2D F r₁ r₂ αp γ δ b)).2.1
  have hdef : definingSet2D αp (bchCode2D F r₁ r₂ αp γ δ b) = bchDefiningSet2D q r₁ r₂ γ δ b :=
    definingSet2D_codeOfDefiningSet2D hα hcop₁ hcop₂ (isQOrbitClosed2D_bchDefiningSet2D q γ δ b)
  rw [hfin, hdef]; refine Nat.sub_le_sub_left ?_ (r₁ * r₂)
  have hconsec : (bchConsecSet2D r₁ r₂ γ δ b).card ≤
      ∑ k ∈ γ, (δ k - 1) * (if k = 0 then r₂ else r₁) := by
    rw [bchConsecSet2D_def]
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun k _ ↦ ?_)
    refine le_trans Finset.card_biUnion_le ?_
    have hslice : ∀ l : ℕ, (bchSlice2D r₁ r₂ k (b k + l)).card =
        if k = 0 then r₂ else r₁ := fun l ↦ by fin_cases k <;> simp
    simp [hslice]
  calc
    (bchDefiningSet2D q r₁ r₂ γ δ b).card
      ≤ ∑ p ∈ bchConsecSet2D r₁ r₂ γ δ b, (qOrbit2D q p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ bchConsecSet2D r₁ r₂ γ δ b, M :=
        Finset.sum_le_sum fun p _ ↦ card_qOrbit2D_le_lcm_multOrderMod hcop₁ hcop₂ p
    _ = M * (bchConsecSet2D r₁ r₂ γ δ b).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ M * ∑ k ∈ γ, (δ k - 1) * (if k = 0 then r₂ else r₁) := Nat.mul_le_mul_left M hconsec

/-- **Maximality of bivariate BCH codes (`\cite[Corollary 35]{BBCS2}`, Section 3, lines 217–218)**:
any abelian code $C$ in $\mathbb{F}_q(r_1, r_2)$ whose defining set $\mathcal{D}_{\hat\alpha}(C)$
contains $\bigcup_{k \in \gamma} \bigcup_{l = 0}^{\delta_k - 2} I(k, \overline{b_k + l})$ is
contained in $B_q(\hat\alpha, \gamma, \delta, b)$, and hence
$\dim_{\mathbb{F}_q}(C) \le \dim_{\mathbb{F}_q} B_q(\hat\alpha, \gamma, \delta, b)$. -/
theorem bchCode2D_maximal [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    {C : AbelianCode F r₁ r₂} {γ : Finset (Fin 2)} {δ b : Fin 2 → ℕ}
    (hsub : bchConsecSet2D r₁ r₂ γ δ b ⊆ definingSet2D αp C) :
    C ≤ bchCode2D F r₁ r₂ αp γ δ b := by
  have hclosed := isQOrbitClosed2D_definingSet2D hα.fst.pow_eq_one hα.snd.pow_eq_one C
  have hDsub : bchDefiningSet2D (Fintype.card F) r₁ r₂ γ δ b ⊆ definingSet2D αp C := by
    intro p hp; rw [bchDefiningSet2D_def, Finset.mem_biUnion] at hp; rcases hp with ⟨c, hc, hpc⟩
    exact (isQOrbitClosed2D_def _ _).mp hclosed c (hsub hc) hpc
  intro f hf; rw [bchCode2D_def, mem_codeOfDefiningSet2D_iff hα.fst.pow_eq_one hα.snd.pow_eq_one]
  exact fun p hp ↦ (mem_definingSet2D_iff.mp (hDsub hp)) f hf

theorem finrank_le_finrank_bchCode2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp)
    {C : AbelianCode F r₁ r₂} {γ : Finset (Fin 2)} {δ b : Fin 2 → ℕ}
    (hsub : bchConsecSet2D r₁ r₂ γ δ b ⊆ definingSet2D αp C) :
    Module.finrank F C ≤ Module.finrank F (bchCode2D F r₁ r₂ αp γ δ b) := by
  have : FiniteDimensional F (AbelianGroupAlg F r₁ r₂) :=
    LinearEquiv.finiteDimensional (coeffMatrix2DLinearEquiv (R := F) (r₁ := r₁) (r₂ := r₂)).symm
  exact Submodule.finrank_mono (show C.restrictScalars F ≤
    (bchCode2D F r₁ r₂ αp γ δ b).restrictScalars F from bchCode2D_maximal hα hsub)

/-- **Example 3.8 (Part 1, Section 3, lines 219–221)**:
in $\mathbb{F}_{2^2}(7, 9)$ ($q = 4, r_1 = 7, r_2 = 9$), the defining set
$\mathcal{D}(C_1) = Q(0, 0) \cup Q(1, 0) \cup Q(3, 0) \cup \bigcup_{t = 0}^6 Q(t, 1)$
equals the defining set of the bivariate BCH code $B_{2^2}(\hat\alpha, \{2\}, \{3\}, \{0\})$. -/
theorem example_3_8_C1 :
    qOrbit2D 4 ((0 : ZMod 7), (0 : ZMod 9)) ∪ qOrbit2D 4 (1, 0) ∪ qOrbit2D 4 (3, 0) ∪
      (Finset.univ : Finset (ZMod 7)).biUnion (fun t ↦ qOrbit2D 4 (t, 1)) =
    bchDefiningSet2D 4 7 9 {1} (fun _ ↦ 3) (fun _ ↦ 0) := by
  have hq : (qOrbit2D 4 : ZMod 7 × ZMod 9 → Finset (ZMod 7 × ZMod 9)) =
      fun p ↦ (Finset.range 3).image
        (fun i : ℕ ↦ (p.1 * (4 : ZMod 7) ^ i, p.2 * (4 : ZMod 9) ^ i)) :=
    _root_.funext (qOrbit2D_eq_image_range (by decide) (by decide) (by decide))
  simp only [bchDefiningSet2D_def, hq]; decide

/-- **Example 3.8 (Part 2, Section 3, lines 219–221)**:
in $\mathbb{F}_{2^2}(7, 9)$ ($q = 4, r_1 = 7, r_2 = 9$), the defining set
$\mathcal{D}(C_2) = \mathcal{D}(C_1) \cup Q(0, 2) \cup Q(0, 3) \cup Q(0, 6)$
equals the defining set of the bivariate BCH code
$B_{2^2}(\hat\alpha, \{1, 2\}, \{2, 3\}, \{0, 0\})$. -/
theorem example_3_8_C2 :
    (qOrbit2D 4 ((0 : ZMod 7), (0 : ZMod 9)) ∪ qOrbit2D 4 (1, 0) ∪ qOrbit2D 4 (3, 0) ∪
      (Finset.univ : Finset (ZMod 7)).biUnion (fun t ↦ qOrbit2D 4 (t, 1))) ∪
      qOrbit2D 4 (0, 2) ∪ qOrbit2D 4 (0, 3) ∪ qOrbit2D 4 (0, 6) =
    bchDefiningSet2D 4 7 9 {0, 1} (fun k ↦ if k = 0 then 2 else 3) (fun _ ↦ 0) := by
  have hq : (qOrbit2D 4 : ZMod 7 × ZMod 9 → Finset (ZMod 7 × ZMod 9)) =
      fun p ↦ (Finset.range 3).image
        (fun i : ℕ ↦ (p.1 * (4 : ZMod 7) ^ i, p.2 * (4 : ZMod 9) ^ i)) :=
    _root_.funext (qOrbit2D_eq_image_range (by decide) (by decide) (by decide))
  simp only [bchDefiningSet2D_def, hq]; decide

/-- **Example 3.8 (code-level statement, Section 3, lines 219–221)**:
for any finite field $F$ of cardinality $4$, extension $L / F$, primitive roots
$\hat\alpha \in U_7 \times U_9 \subseteq L \times L$, and abelian codes $C_1, C_2 \subseteq
F(7, 9)$ with the specified defining sets, $C_1 = B_{2^2}(\hat\alpha, \{2\}, \{3\}, \{0\})$ and
$C_2 = B_{2^2}(\hat\alpha, \{1, 2\}, \{2, 3\}, \{0, 0\})$. -/
theorem example_3_8_codes (hcard : Fintype.card F = 4) {αp : L × L}
    (hα : IsBivariatePrimitiveRoot 7 9 αp) {C₁ C₂ : AbelianCode F 7 9}
    (hC₁ : definingSet2D αp C₁ =
      qOrbit2D 4 ((0 : ZMod 7), (0 : ZMod 9)) ∪ qOrbit2D 4 (1, 0) ∪ qOrbit2D 4 (3, 0) ∪
        (Finset.univ : Finset (ZMod 7)).biUnion (fun t ↦ qOrbit2D 4 (t, 1)))
    (hC₂ : definingSet2D αp C₂ =
      definingSet2D αp C₁ ∪ qOrbit2D 4 (0, 2) ∪ qOrbit2D 4 (0, 3) ∪ qOrbit2D 4 (0, 6)) :
    C₁ = bchCode2D F 7 9 αp {1} (fun _ ↦ 3) (fun _ ↦ 0) ∧
      C₂ = bchCode2D F 7 9 αp {0, 1} (fun k ↦ if k = 0 then 2 else 3) (fun _ ↦ 0) := by
  have hcop₁ : Nat.Coprime 7 (Fintype.card F) := by rw [hcard]; decide
  have hcop₂ : Nat.Coprime 9 (Fintype.card F) := by rw [hcard]; decide
  refine ⟨?_, ?_⟩
  · rw [← codeOfDefiningSet2D_definingSet2D hα hcop₁ hcop₂ C₁, hC₁, example_3_8_C1,
      bchCode2D_def, hcard]
  · rw [← codeOfDefiningSet2D_definingSet2D hα hcop₁ hcop₂ C₂, hC₂, hC₁, example_3_8_C2,
      bchCode2D_def, hcard]

omit [Field L] [Algebra F L] in
/-- The 1D BCH defining set `bchDefiningSet1D` coincides with the canonical
`Coding.bchDefiningSet`. -/
theorem bchDefiningSet1D_eq_bchDefiningSet [NeZero r] (q b δ : ℕ) :
    bchDefiningSet1D q r b δ = Coding.bchDefiningSet q r δ (b : ℤ) := by
  ext x
  rw [bchDefiningSet1D_def, bchConsecSet1D_def, Coding.mem_bchDefiningSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hxa⟩
    rcases Finset.mem_image.mp ha with ⟨l, hl, rfl⟩
    refine ⟨l, Finset.mem_range.mp hl, ?_⟩
    rw [← qOrbit1D_eq_cyclotomicCoset]
    simpa [Nat.cast_add] using hxa
  · rintro ⟨l, hl, hxl⟩
    refine ⟨((b + l : ℕ) : ZMod r), Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩, ?_⟩
    rw [qOrbit1D_eq_cyclotomicCoset]
    simpa [Nat.cast_add] using hxl

omit [Fintype F] in
/-- Root evaluation `evalAtRoot1D` on a reindexed codeword coincides with polynomial evaluation
`Polynomial.aeval (α ^ a.val) (TauCeti.codewordToPoly v)`. -/
theorem evalAtRoot1D_finEquiv_eq_aeval_codewordToPoly [NeZero r] {α : L}
    (hα : α ^ r = 1) (v : Fin r → F) (a : ZMod r) :
    evalAtRoot1D (ofCoeffVec1D (fun z : ZMod r ↦ v ((ZMod.finEquiv r).symm z))) α a =
      Polynomial.aeval (α ^ a.val) (TauCeti.codewordToPoly v) := by
  have hcw : TauCeti.codewordToPoly v = ∑ i : Fin r, Polynomial.monomial (i : ℕ) (v i) := by
    rw [TauCeti.codewordToPoly_def]; rfl
  rw [evalAtRoot1D_def, hcw, map_sum]
  refine Fintype.sum_equiv ((ZMod.finEquiv r).symm : ZMod r ≃ Fin r) _ _ fun z ↦ ?_
  simp only [RingEquiv.coe_toEquiv, coeff_ofCoeffVec1D, Polynomial.aeval_monomial]
  congr 1
  rw [← zmodPow_def α a, zmodPow_pow_nat hα a ((ZMod.finEquiv r).symm z : ℕ)]
  congr 1
  rw [mul_comm, ← ZMod.finEquiv_apply, RingEquiv.apply_symm_apply]

omit [Fintype F] in
/-- The defining set `definingSet1D α C` coincides with the canonical
`Coding.definingSet α (toFinLinearCode1D C)`. -/
theorem definingSet1D_eq_definingSet_toFinLinearCode1D [NeZero r] {α : L}
    (hα : α ^ r = 1) (C : CyclicIdealCode F r) :
    definingSet1D α C = Coding.definingSet α (toFinLinearCode1D C) := by
  ext a
  rw [mem_definingSet1D_iff, Coding.mem_definingSet]
  constructor
  · intro h v hv
    rw [← evalAtRoot1D_finEquiv_eq_aeval_codewordToPoly hα v a]
    exact h _ (mem_toFinLinearCode1D_iff.mp hv)
  · intro h c hc
    let v : Fin r → F := fun j ↦ c.coeff (ZMod.finEquiv r j)
    have hv : v ∈ toFinLinearCode1D C := by
      rw [mem_toFinLinearCode1D_iff]
      convert hc using 2
      ext z
      simp only [v, RingEquiv.apply_symm_apply, coeff_ofCoeffVec1D]
    have hc_eq : ofCoeffVec1D (fun z : ZMod r ↦ v ((ZMod.finEquiv r).symm z)) = c := by
      ext z
      simp [v]
    rw [← hc_eq, evalAtRoot1D_finEquiv_eq_aeval_codewordToPoly hα v a]
    exact h v hv

/-- Under the `Fin r` reindexing `toFinLinearCode1D`, `bchCode1D F r α b δ` coincides with the
canonical `PaperLib` BCH code `Coding.bchCode F r α δ (b : ℤ)`. -/
theorem toFinLinearCode1D_bchCode1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (b δ : ℕ) :
    toFinLinearCode1D (bchCode1D F r α b δ) = Coding.bchCode F r α δ (b : ℤ) := by
  ext v
  rw [mem_toFinLinearCode1D_iff, bchCode1D_def,
    mem_codeOfDefiningSet1D_iff hα.pow_eq_one,
    Coding.mem_bchCode_iff_forall_aeval_eq_zero F hα,
    bchDefiningSet1D_eq_bchDefiningSet]
  refine forall₂_congr fun a _ ↦ ?_
  rw [evalAtRoot1D_finEquiv_eq_aeval_codewordToPoly hα.pow_eq_one v a]

/-- Concrete non-vacuity witness for Example 3.8 in $\mathbb{F}_{2^2}(7, 9)$ over
$F = \mathrm{GaloisField}\ 2\ 2$ inside the splitting field $L$ of $X^{63} - 1$ over $F$. -/
theorem exists_example_3_8_witness :
    let F := GaloisField 2 2
    let L := Polynomial.SplittingField (Polynomial.X ^ 63 - 1 : Polynomial F)
    let _ : Fintype F := Fintype.ofFinite F
    ∃ (αp : L × L) (C₁ C₂ : AbelianCode F 7 9),
      IsBivariatePrimitiveRoot 7 9 αp ∧
      definingSet2D αp C₁ =
        qOrbit2D 4 ((0 : ZMod 7), (0 : ZMod 9)) ∪ qOrbit2D 4 (1, 0) ∪ qOrbit2D 4 (3, 0) ∪
          (Finset.univ : Finset (ZMod 7)).biUnion (fun t ↦ qOrbit2D 4 (t, 1)) ∧
      definingSet2D αp C₂ =
        definingSet2D αp C₁ ∪ qOrbit2D 4 (0, 2) ∪ qOrbit2D 4 (0, 3) ∪ qOrbit2D 4 (0, 6) ∧
      C₁ = bchCode2D F 7 9 αp {1} (fun _ ↦ 3) (fun _ ↦ 0) ∧
      C₂ = bchCode2D F 7 9 αp {0, 1} (fun k ↦ if k = 0 then 2 else 3) (fun _ ↦ 0) := by
  let F := GaloisField 2 2
  let L := Polynomial.SplittingField (Polynomial.X ^ 63 - 1 : Polynomial F)
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq L := Classical.decEq L
  have hf_sep : (Polynomial.X ^ 63 - Polynomial.C (1 : F)).Separable := by
    refine Polynomial.separable_X_pow_sub_C 1 (fun h ↦ ?_) one_ne_zero
    have := (CharP.cast_eq_zero_iff F 2 63).mp h
    omega
  let fL : Polynomial L := Polynomial.X ^ 63 - Polynomial.C 1
  have hf_map_eq : (Polynomial.X ^ 63 - Polynomial.C (1 : F)).map (algebraMap F L) = fL := by
    simp [fL]
  have hf_map_sep : fL.Separable := hf_map_eq ▸ hf_sep.map
  have hf_splits : fL.Splits := by
    have hsp := Polynomial.IsSplittingField.splits L (Polynomial.X ^ 63 - 1 : Polynomial F)
    have heq : (Polynomial.X ^ 63 - 1 : Polynomial F).map (algebraMap F L) = fL := by
      simp [fL]
    rwa [heq] at hsp
  have hdeg : fL.natDegree = 63 := by
    simpa [fL] using (Polynomial.natDegree_X_pow_sub_C (n := 63) (1 : L))
  have hroots_card : fL.roots.card = 63 := by
    rw [← hf_splits.natDegree_eq_card_roots, hdeg]
  have hnodup : fL.roots.Nodup := Polynomial.nodup_roots hf_map_sep
  have hne0 : fL ≠ 0 := by simpa [fL] using Polynomial.X_pow_sub_C_ne_zero (by decide) (1 : L)
  let R : Finset L := fL.roots.toFinset
  have hR_card : R.card = 63 := by rw [Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  have hpow63 : ∀ x ∈ R, x ^ 63 = 1 := fun x hx ↦ by
    have hr :=
      (Polynomial.mem_roots hne0).mp (Multiset.mem_toFinset.mp (show x ∈ fL.roots.toFinset from hx))
    simpa [fL, sub_eq_zero] using hr
  let toRoot : R → ↥(rootsOfUnity 63 L) := fun ⟨x, hx⟩ ↦
    ⟨Units.mk0 x (fun h0 ↦ by have h := hpow63 x hx; simp [h0] at h), by
      rw [mem_rootsOfUnity]; ext; simp [hpow63 x hx]⟩
  have hinj : Function.Injective toRoot := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
    have hval := congr_arg (fun z : ↥(rootsOfUnity 63 L) ↦ ((z : Lˣ) : L)) hxy
    exact Subtype.ext hval
  have hle_card : 63 ≤ Nat.card ↥(rootsOfUnity 63 L) := by
    calc 63 = R.card := hR_card.symm
      _ = Nat.card R := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card ↥(rootsOfUnity 63 L) := Nat.card_le_card_of_injective toRoot hinj
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := ↥(rootsOfUnity 63 L))
  have hord_u : orderOf u = Nat.card ↥(rootsOfUnity 63 L) :=
    orderOf_eq_card_of_forall_mem_zpowers hu
  have hu63 : u ^ 63 = 1 := by
    ext1; exact (mem_rootsOfUnity 63 u.1).mp u.2
  have hdvd63 : orderOf u ∣ 63 := orderOf_dvd_iff_pow_eq_one.mpr hu63
  have hord_eq : orderOf ((u : Lˣ) : L) = 63 := by
    have hcard63 : Nat.card ↥(rootsOfUnity 63 L) = 63 :=
      le_antisymm (Nat.le_of_dvd (by decide) (hord_u ▸ hdvd63)) hle_card
    have ho1 : orderOf (u : Lˣ) = orderOf u := Subgroup.orderOf_coe u
    rw [orderOf_units, ho1, hord_u, hcard63]
  have hprim63 : IsPrimitiveRoot ((u : Lˣ) : L) 63 := IsPrimitiveRoot.iff_orderOf.mpr hord_eq
  have hα₁ : IsPrimitiveRoot (((u : Lˣ) : L) ^ 9) 7 :=
    hprim63.pow_of_dvd (by decide) (by decide)
  have hα₂ : IsPrimitiveRoot (((u : Lˣ) : L) ^ 7) 9 :=
    hprim63.pow_of_dvd (by decide) (by decide)
  let αp : L × L := ((((u : Lˣ) : L) ^ 9), (((u : Lˣ) : L) ^ 7))
  have hα : IsBivariatePrimitiveRoot 7 9 αp :=
    (isBivariatePrimitiveRoot_def 7 9 αp).mpr ⟨hα₁, hα₂⟩
  have hcardF : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 2 2 (by decide)
  have hcop₁ : Nat.Coprime 7 (Fintype.card F) := by rw [hcardF]; decide
  have hcop₂ : Nat.Coprime 9 (Fintype.card F) := by rw [hcardF]; decide
  let D₁ := bchDefiningSet2D 4 7 9 {1} (fun _ ↦ 3) (fun _ ↦ 0)
  let D₂ := bchDefiningSet2D 4 7 9 {0, 1} (fun k ↦ if k = 0 then 2 else 3) (fun _ ↦ 0)
  let C₁ : AbelianCode F 7 9 := codeOfDefiningSet2D F αp D₁
  let C₂ : AbelianCode F 7 9 := codeOfDefiningSet2D F αp D₂
  have hdef₁ : definingSet2D αp C₁ = D₁ :=
    definingSet2D_codeOfDefiningSet2D hα hcop₁ hcop₂
      (hcardF ▸ isQOrbitClosed2D_bchDefiningSet2D 4 {1} _ _)
  have hdef₂ : definingSet2D αp C₂ = D₂ :=
    definingSet2D_codeOfDefiningSet2D hα hcop₁ hcop₂
      (hcardF ▸ isQOrbitClosed2D_bchDefiningSet2D 4 {0, 1} _ _)
  have hC₁ : definingSet2D αp C₁ =
      qOrbit2D 4 ((0 : ZMod 7), (0 : ZMod 9)) ∪ qOrbit2D 4 (1, 0) ∪ qOrbit2D 4 (3, 0) ∪
        (Finset.univ : Finset (ZMod 7)).biUnion (fun t ↦ qOrbit2D 4 (t, 1)) := by
    rw [hdef₁, example_3_8_C1]
  have hC₂ : definingSet2D αp C₂ =
      definingSet2D αp C₁ ∪ qOrbit2D 4 (0, 2) ∪ qOrbit2D 4 (0, 3) ∪ qOrbit2D 4 (0, 6) := by
    rw [hdef₂, hC₁, example_3_8_C2]
  exact ⟨αp, C₁, C₂, hα, hC₁, hC₂, example_3_8_codes hcardF hα hC₁ hC₂⟩

end MultivariateBCHCodes

end Papers.arxiv_2402_04295
