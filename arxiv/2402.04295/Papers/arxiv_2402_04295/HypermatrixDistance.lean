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

public import Papers.arxiv_2402_04295.SemisimpleCodes

/-!
# Section 3 (Part 1): Hypermatrix Strong Apparent Distance and Spectral Weight Bounds

This module formalizes Definitions 3.1–3.2 and the spectral weight bounds (Section 3, lines
134–179) of José Joaquín Bernal, Diana H.
Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying dimension of
cyclic codes"* (`arXiv:2402.04295v1`):

1. **Consecutive zero hypercolumns (Definition 3.1)**:
   `consecZeroLen1D` ($\omega_v(b)$), `consecZeroIndices1D` ($CH_v(b)$), `consecZeroRowLen2D`
   ($\omega_M(1, b)$), and `consecZeroColLen2D` ($\omega_M(2, b)$).
2. **Strong apparent distance of vectors and $I$-matrices (Definition 3.2)**:
   `strongApparentDistVec` ($sd^*(v)$), `epsMatrixRow2D` ($\epsilon_M(1)$), `epsMatrixCol2D`
   ($\epsilon_M(2)$), `maxConsecZeroRow2D` ($\omega_M(1)$), `maxConsecZeroCol2D` ($\omega_M(2)$),
   `strongApparentDistMatrixVar1` ($sd_1^*(M)$), `strongApparentDistMatrixVar2` ($sd_2^*(M)$), and
   `strongApparentDistMatrix2D` ($sd^*(M)$).
3. **1D and 2D spectral (BCH / Camion) weight bounds**:
   `strongApparentDistVec_dft1D_le_hammingWeight1D` and
   `strongApparentDistMatrix2D_dft2D_le_hammingWeight2D`
   ($\omega(f) \ge sd^*(M(\varphi_{\hat\alpha, f}))$).

## Main declarations

* `Papers.arxiv_2402_04295.consecZeroLen1D`, `Papers.arxiv_2402_04295.consecZeroIndices1D`,
  `Papers.arxiv_2402_04295.consecZeroRowLen2D`, `Papers.arxiv_2402_04295.consecZeroColLen2D`.
* `Papers.arxiv_2402_04295.strongApparentDistVec`,
  `Papers.arxiv_2402_04295.strongApparentDistMatrix2D`,
  `Papers.arxiv_2402_04295.strongApparentDistVec_dft1D_le_hammingWeight1D`,
  `Papers.arxiv_2402_04295.strongApparentDistMatrix2D_dft2D_le_hammingWeight2D`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Definition 3.1 (`\label{hipercolumnas cero consecutivas}`, lines 140–146).
  * Definition 3.2 (`\label{DAF hipermatrices}`, lines 149–167).
  * Section 3 (line 178): spectral weight bound $\omega(f) \ge sd^*(M(\varphi_{\hat\alpha, f}))$.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2402_04295

/-! ### Consecutive zero hypercolumns and strong apparent distance of vectors and matrices -/

section HypermatrixStrongApparentDistance

variable {R S : Type*} {r r₁ r₂ : ℕ}

/-- Number of consecutive zero entries $\omega_v(b)$ of a vector $v : \mathbb{Z}_r \to R$ starting
at $b \in \mathbb{Z}_r$ (Definition 3.1,
lines 140–146). -/
noncomputable def consecZeroLen1D [Zero R] (v : ZMod r → R) (b : ZMod r) : ℕ := by
  classical exact if h : ∃ m : ℕ, v (b + (m : ZMod r)) ≠ 0 then Nat.find h else 0

/-- Defining equation for `consecZeroLen1D`. -/
theorem consecZeroLen1D_def [Zero R] (v : ZMod r → R) (b : ZMod r) :
    consecZeroLen1D v b =
      by classical exact if h : ∃ m : ℕ, v (b + (m : ZMod r)) ≠ 0 then Nat.find h else 0 := (rfl)

/-- The set $CH_v(b) = \{b_0, \dots, b_l\} \subseteq \mathbb{Z}_r$ of consecutive zero positions of
$v$ starting at $b = b_0$ (Definition 3.1, line 142). -/
noncomputable def consecZeroIndices1D [Zero R] (v : ZMod r → R) (b : ZMod r) : Finset (ZMod r) :=
  (Finset.range (consecZeroLen1D v b)).image (fun j : ℕ ↦ b + (j : ZMod r))

theorem consecZeroIndices1D_def [Zero R] (v : ZMod r → R) (b : ZMod r) :
    consecZeroIndices1D v b =
      (Finset.range (consecZeroLen1D v b)).image (fun j : ℕ ↦ b + (j : ZMod r)) := (rfl)

@[simp] theorem consecZeroLen1D_zero [Zero R] (b : ZMod r) :
    consecZeroLen1D (0 : ZMod r → R) b = 0 := by classical simp [consecZeroLen1D_def]

theorem consecZeroLen1D_eq_zero_of_ne_zero [Zero R] {v : ZMod r → R} {b : ZMod r}
    (hb : v b ≠ 0) : consecZeroLen1D v b = 0 := by
  classical
  have hex : ∃ m : ℕ, v (b + (m : ZMod r)) ≠ 0 := ⟨0, by simpa using hb⟩
  simp only [consecZeroLen1D_def, hex, ↓reduceDIte, Nat.find_eq_zero]; simpa using hb

theorem apply_add_eq_zero_of_lt_consecZeroLen1D [Zero R] {v : ZMod r → R} {b : ZMod r}
    {j : ℕ} (hj : j < consecZeroLen1D v b) : v (b + (j : ZMod r)) = 0 := by
  classical
  rw [consecZeroLen1D_def] at hj; split_ifs at hj with hex
  · exact not_not.mp (Nat.find_min hex hj)
  · exact absurd hj (Nat.not_lt_zero j)

theorem exists_add_natCast_ne_zero_of_ne_zero [Zero R] [NeZero r] {v : ZMod r → R}
    (hv : v ≠ 0) (b : ZMod r) : ∃ m < r, v (b + (m : ZMod r)) ≠ 0 := by
  have hex : ∃ i : ZMod r, v i ≠ 0 := by by_contra h; push Not at h; exact hv (_root_.funext h)
  rcases hex with ⟨i, hi⟩
  refine ⟨(i - b).val, (i - b).val_lt, ?_⟩; rwa [ZMod.natCast_zmod_val, add_sub_cancel]

theorem apply_add_consecZeroLen1D_ne_zero [Zero R] [NeZero r] {v : ZMod r → R}
    (hv : v ≠ 0) (b : ZMod r) : v (b + (consecZeroLen1D v b : ZMod r)) ≠ 0 := by
  classical
  rcases exists_add_natCast_ne_zero_of_ne_zero hv b with ⟨m, _, hm⟩
  have hex : ∃ m : ℕ, v (b + (m : ZMod r)) ≠ 0 := ⟨m, hm⟩
  simp only [consecZeroLen1D_def, hex, ↓reduceDIte]; exact Nat.find_spec hex

theorem consecZeroLen1D_lt [Zero R] [NeZero r] {v : ZMod r → R}
    (hv : v ≠ 0) (b : ZMod r) : consecZeroLen1D v b < r := by
  classical
  rcases exists_add_natCast_ne_zero_of_ne_zero hv b with ⟨m, hmr, hm⟩
  have hex : ∃ m : ℕ, v (b + (m : ZMod r)) ≠ 0 := ⟨m, hm⟩
  simp only [consecZeroLen1D_def, hex, ↓reduceDIte]; exact lt_of_le_of_lt (Nat.find_min' hex hm) hmr

theorem consecZeroLen1D_le [Zero R] [NeZero r] (v : ZMod r → R) (b : ZMod r) :
    consecZeroLen1D v b ≤ r := by
  classical by_cases hv : v = 0; · subst hv; simp
  · exact (consecZeroLen1D_lt hv b).le

@[simp] theorem card_consecZeroIndices1D [Zero R] [NeZero r] (v : ZMod r → R) (b : ZMod r) :
    (consecZeroIndices1D v b).card = consecZeroLen1D v b := by
  rw [consecZeroIndices1D_def, Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_range] at hx hy
  have hle := consecZeroLen1D_le v b
  have hval := congr_arg ZMod.val (add_left_cancel hxy)
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hx hle),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hy hle)] at hval

theorem le_consecZeroLen1D_of_forall_lt [Zero R] [NeZero r] {v : ZMod r → R}
    (hv : v ≠ 0) {b : ZMod r} {k : ℕ}
    (hk : ∀ j < k, v (b + (j : ZMod r)) = 0) : k ≤ consecZeroLen1D v b := by
  by_contra hlt; push Not at hlt; exact apply_add_consecZeroLen1D_ne_zero hv b (hk _ hlt)

theorem consecZeroLen1D_eq_iff [Zero R] [NeZero r] {v : ZMod r → R}
    (hv : v ≠ 0) {b : ZMod r} {k : ℕ} :
    consecZeroLen1D v b = k ↔
      (∀ j < k, v (b + (j : ZMod r)) = 0) ∧ v (b + (k : ZMod r)) ≠ 0 := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ hj ↦ apply_add_eq_zero_of_lt_consecZeroLen1D hj,
    apply_add_consecZeroLen1D_ne_zero hv b⟩, fun ⟨hzero, hne⟩ ↦ ?_⟩
  refine le_antisymm ?_ (le_consecZeroLen1D_of_forall_lt hv hzero)
  by_contra hlt; push Not at hlt; exact hne (apply_add_eq_zero_of_lt_consecZeroLen1D hlt)

/-- If $v_1$ and $v_2$ have the same zero positions, then $\omega_{v_1}(b) = \omega_{v_2}(b)$. -/
theorem consecZeroLen1D_congr [Zero R] [Zero S] {v₁ : ZMod r → R} {v₂ : ZMod r → S}
    (h : ∀ i : ZMod r, v₁ i = 0 ↔ v₂ i = 0) (b : ZMod r) :
    consecZeroLen1D v₁ b = consecZeroLen1D v₂ b := by
  classical
  have hne : ∀ m : ℕ, v₁ (b + (m : ZMod r)) ≠ 0 ↔ v₂ (b + (m : ZMod r)) ≠ 0 :=
    fun _ ↦ not_iff_not.mpr (h _)
  simp_rw [consecZeroLen1D_def, hne]

/-- If every zero of $v_2$ is a zero of $v_1$ and $v_1 \ne 0$, then
$\omega_{v_2}(b) \le \omega_{v_1}(b)$. -/
theorem consecZeroLen1D_le_of_imp_eq_zero [Zero R] [Zero S] [NeZero r]
    {v₁ : ZMod r → R} {v₂ : ZMod r → S}
    (hv₁ : v₁ ≠ 0) (himp : ∀ i : ZMod r, v₂ i = 0 → v₁ i = 0) (b : ZMod r) :
    consecZeroLen1D v₂ b ≤ consecZeroLen1D v₁ b :=
  le_consecZeroLen1D_of_forall_lt hv₁ fun _ hj ↦
    himp _ (apply_add_eq_zero_of_lt_consecZeroLen1D hj)

/-- Number of consecutive zero rows $\omega_M(1, b)$ of an $I$-matrix $M$ starting at row $b$
(Definition 3.1, lines 140–146). -/
noncomputable def consecZeroRowLen2D [Zero R] (M : ZMod r₁ × ZMod r₂ → R) (b : ZMod r₁) : ℕ :=
  consecZeroLen1D (matrixRow M) b

theorem consecZeroRowLen2D_def [Zero R] (M : ZMod r₁ × ZMod r₂ → R) (b : ZMod r₁) :
    consecZeroRowLen2D M b = consecZeroLen1D (matrixRow M) b := (rfl)

/-- Number of consecutive zero columns $\omega_M(2, b)$ of an $I$-matrix $M$ starting at column $b$
(Definition 3.1, lines 140–146). -/
noncomputable def consecZeroColLen2D [Zero R] (M : ZMod r₁ × ZMod r₂ → R) (b : ZMod r₂) : ℕ :=
  consecZeroLen1D (matrixCol M) b

theorem consecZeroColLen2D_def [Zero R] (M : ZMod r₁ × ZMod r₂ → R) (b : ZMod r₂) :
    consecZeroColLen2D M b = consecZeroLen1D (matrixCol M) b := (rfl)

/-- The strong apparent distance $sd^*(v)$ of a vector $v : \mathbb{Z}_r \to R$
(Definition 3.2, items 1–2, lines 151–153). -/
noncomputable def strongApparentDistVec [Zero R] [NeZero r] (v : ZMod r → R) : ℕ := by
  classical exact if v = 0 then 0 else Finset.univ.sup (fun b : ZMod r ↦ consecZeroLen1D v b + 1)

theorem strongApparentDistVec_def [Zero R] [NeZero r] (v : ZMod r → R) :
    strongApparentDistVec v =
      by classical exact
        if v = 0 then 0 else Finset.univ.sup (fun b : ZMod r ↦ consecZeroLen1D v b + 1) := (rfl)

@[simp] theorem strongApparentDistVec_zero [Zero R] [NeZero r] :
    strongApparentDistVec (0 : ZMod r → R) = 0 := by classical simp [strongApparentDistVec_def]

theorem strongApparentDistVec_of_ne_zero [Zero R] [NeZero r] {v : ZMod r → R} (hv : v ≠ 0) :
    strongApparentDistVec v = Finset.univ.sup (fun b : ZMod r ↦ consecZeroLen1D v b + 1) := by
  classical simp [strongApparentDistVec_def, hv]

theorem consecZeroLen1D_add_one_le_strongApparentDistVec [Zero R] [NeZero r]
    {v : ZMod r → R} (hv : v ≠ 0) (b : ZMod r) :
    consecZeroLen1D v b + 1 ≤ strongApparentDistVec v := by
  rw [strongApparentDistVec_of_ne_zero hv]
  exact Finset.le_sup (f := fun x : ZMod r ↦ consecZeroLen1D v x + 1) (Finset.mem_univ b)

theorem one_le_strongApparentDistVec_of_ne_zero [Zero R] [NeZero r] {v : ZMod r → R} (hv : v ≠ 0) :
    1 ≤ strongApparentDistVec v :=
  le_trans (Nat.le_add_left 1 _) (consecZeroLen1D_add_one_le_strongApparentDistVec hv 0)

@[simp] theorem strongApparentDistVec_eq_zero_iff [Zero R] [NeZero r] {v : ZMod r → R} :
    strongApparentDistVec v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ strongApparentDistVec_zero⟩
  by_contra hv; have := one_le_strongApparentDistVec_of_ne_zero hv; omega

theorem strongApparentDistVec_le [Zero R] [NeZero r] (v : ZMod r → R) :
    strongApparentDistVec v ≤ r := by
  classical by_cases hv : v = 0; · subst hv; simp
  · rw [strongApparentDistVec_of_ne_zero hv, Finset.sup_le_iff]
    exact fun b _ ↦ consecZeroLen1D_lt hv b

/-- If $v$ is nonzero at every coordinate, then $sd^*(v) = 1$. -/
theorem strongApparentDistVec_eq_one_of_forall_ne_zero [Zero R] [NeZero r]
    {v : ZMod r → R} (h : ∀ b : ZMod r, v b ≠ 0) : strongApparentDistVec v = 1 := by
  have hv : v ≠ 0 := fun h0 ↦ h 0 (congr_fun h0 0)
  refine le_antisymm ?_ (one_le_strongApparentDistVec_of_ne_zero hv)
  rw [strongApparentDistVec_of_ne_zero hv, Finset.sup_le_iff]
  intro b _; rw [consecZeroLen1D_eq_zero_of_ne_zero (h b)]

theorem strongApparentDistVec_congr [Zero R] [Zero S] [NeZero r]
    {v₁ : ZMod r → R} {v₂ : ZMod r → S} (h : ∀ i : ZMod r, v₁ i = 0 ↔ v₂ i = 0) :
    strongApparentDistVec v₁ = strongApparentDistVec v₂ := by
  classical
  have h0 : v₁ = 0 ↔ v₂ = 0 := by simp only [funext_iff, Pi.zero_apply, h]
  simp_rw [strongApparentDistVec_def, h0, consecZeroLen1D_congr h]

/-- Maximum row strong apparent distance $\epsilon_M(1)$ (Definition 3.2, item 3, line 157). -/
noncomputable def epsMatrixRow2D [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  Finset.univ.sup (fun i : ZMod r₁ ↦ strongApparentDistVec (matrixRow M i))

theorem epsMatrixRow2D_def [Zero R] [NeZero r₁] [NeZero r₂] (M : ZMod r₁ × ZMod r₂ → R) :
    epsMatrixRow2D M = Finset.univ.sup (fun i : ZMod r₁ ↦ strongApparentDistVec (matrixRow M i)) :=
  (rfl)

/-- Maximum column strong apparent distance $\epsilon_M(2)$ (Definition 3.2, item 3, line 157). -/
noncomputable def epsMatrixCol2D [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  Finset.univ.sup (fun j : ZMod r₂ ↦ strongApparentDistVec (matrixCol M j))

theorem epsMatrixCol2D_def [Zero R] [NeZero r₁] [NeZero r₂] (M : ZMod r₁ × ZMod r₂ → R) :
    epsMatrixCol2D M = Finset.univ.sup (fun j : ZMod r₂ ↦ strongApparentDistVec (matrixCol M j)) :=
  (rfl)

/-- Maximum consecutive zero rows $\omega_M(1)$ (Definition 3.2, item 3, line 158). -/
noncomputable def maxConsecZeroRow2D [Zero R] [NeZero r₁] (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  Finset.univ.sup (fun i : ZMod r₁ ↦ consecZeroRowLen2D M i)

theorem maxConsecZeroRow2D_def [Zero R] [NeZero r₁] (M : ZMod r₁ × ZMod r₂ → R) :
    maxConsecZeroRow2D M = Finset.univ.sup (fun i : ZMod r₁ ↦ consecZeroRowLen2D M i) := (rfl)

/-- Maximum consecutive zero columns $\omega_M(2)$ (Definition 3.2, item 3, line 158). -/
noncomputable def maxConsecZeroCol2D [Zero R] [NeZero r₂] (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  Finset.univ.sup (fun j : ZMod r₂ ↦ consecZeroColLen2D M j)

theorem maxConsecZeroCol2D_def [Zero R] [NeZero r₂] (M : ZMod r₁ × ZMod r₂ → R) :
    maxConsecZeroCol2D M = Finset.univ.sup (fun j : ZMod r₂ ↦ consecZeroColLen2D M j) := (rfl)

/-- First-variable strong apparent distance $sd_1^*(M) = \epsilon_M(1) \cdot (\omega_M(1) + 1)$
(Definition 3.2, item 3.1, lines 163–164). -/
noncomputable def strongApparentDistMatrixVar1 [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  epsMatrixRow2D M * (maxConsecZeroRow2D M + 1)

theorem strongApparentDistMatrixVar1_def [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    strongApparentDistMatrixVar1 M = epsMatrixRow2D M * (maxConsecZeroRow2D M + 1) := (rfl)

/-- Second-variable strong apparent distance $sd_2^*(M) = \epsilon_M(2) \cdot (\omega_M(2) + 1)$
(Definition 3.2, item 3.1, lines 163–164). -/
noncomputable def strongApparentDistMatrixVar2 [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  epsMatrixCol2D M * (maxConsecZeroCol2D M + 1)

theorem strongApparentDistMatrixVar2_def [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    strongApparentDistMatrixVar2 M = epsMatrixCol2D M * (maxConsecZeroCol2D M + 1) := (rfl)

/-- The strong apparent distance $sd^*(M) = \max \{sd_1^*(M), sd_2^*(M)\}$ of an $I$-matrix $M$
(Definition 3.2, item 3.2, line 165). -/
noncomputable def strongApparentDistMatrix2D [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : ℕ :=
  max (strongApparentDistMatrixVar1 M) (strongApparentDistMatrixVar2 M)

theorem strongApparentDistMatrix2D_def [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    strongApparentDistMatrix2D M =
      max (strongApparentDistMatrixVar1 M) (strongApparentDistMatrixVar2 M) := (rfl)

@[simp]
theorem strongApparentDistMatrix2D_zero [Zero R] [NeZero r₁] [NeZero r₂] :
    strongApparentDistMatrix2D (0 : ZMod r₁ × ZMod r₂ → R) = 0 := by
  have hrow0 : ∀ i : ZMod r₁, matrixRow (0 : ZMod r₁ × ZMod r₂ → R) i = 0 :=
    fun i ↦ _root_.funext fun j ↦ matrixRow_apply 0 i j
  have hcol0 : ∀ j : ZMod r₂, matrixCol (0 : ZMod r₁ × ZMod r₂ → R) j = 0 :=
    fun j ↦ _root_.funext fun i ↦ matrixCol_apply 0 j i
  have h1 : epsMatrixRow2D (0 : ZMod r₁ × ZMod r₂ → R) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ by rw [hrow0 i, strongApparentDistVec_zero])
  have h2 : epsMatrixCol2D (0 : ZMod r₁ × ZMod r₂ → R) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ by rw [hcol0 j, strongApparentDistVec_zero])
  simp [strongApparentDistMatrix2D_def, strongApparentDistMatrixVar1_def,
    strongApparentDistMatrixVar2_def, h1, h2]

theorem one_le_epsMatrixRow2D_of_ne_zero [Zero R] [NeZero r₁] [NeZero r₂]
    {M : ZMod r₁ × ZMod r₂ → R} (hM : M ≠ 0) : 1 ≤ epsMatrixRow2D M := by
  have hex : ∃ p : ZMod r₁ × ZMod r₂, M p ≠ 0 := by
    by_contra h; push Not at h; exact hM (_root_.funext h)
  rcases hex with ⟨⟨i, j⟩, hij⟩
  have hrow : matrixRow M i ≠ 0 := fun h0 ↦ hij (by simpa [matrixRow_apply] using congr_fun h0 j)
  exact le_trans (one_le_strongApparentDistVec_of_ne_zero hrow)
    (Finset.le_sup (f := fun x : ZMod r₁ ↦ strongApparentDistVec (matrixRow M x))
      (Finset.mem_univ i))

theorem one_le_epsMatrixCol2D_of_ne_zero [Zero R] [NeZero r₁] [NeZero r₂]
    {M : ZMod r₁ × ZMod r₂ → R} (hM : M ≠ 0) : 1 ≤ epsMatrixCol2D M := by
  have hex : ∃ p : ZMod r₁ × ZMod r₂, M p ≠ 0 := by
    by_contra h; push Not at h; exact hM (_root_.funext h)
  rcases hex with ⟨⟨i, j⟩, hij⟩
  have hcol : matrixCol M j ≠ 0 := fun h0 ↦ hij (by simpa [matrixCol_apply] using congr_fun h0 i)
  exact le_trans (one_le_strongApparentDistVec_of_ne_zero hcol)
    (Finset.le_sup (f := fun y : ZMod r₂ ↦ strongApparentDistVec (matrixCol M y))
      (Finset.mem_univ j))

theorem strongApparentDistMatrix2D_le [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : strongApparentDistMatrix2D M ≤ r₁ * r₂ := by
  rw [strongApparentDistMatrix2D_def, max_le_iff]; constructor
  · rw [strongApparentDistMatrixVar1_def]
    by_cases hM : matrixRow M = 0
    · have heps : epsMatrixRow2D M = 0 := Nat.eq_zero_of_le_zero
        (Finset.sup_le fun i _ ↦ by rw [congr_fun hM i, Pi.zero_apply, strongApparentDistVec_zero])
      simp [heps]
    · rw [mul_comm]
      refine Nat.mul_le_mul ?_ (Finset.sup_le fun i _ ↦ strongApparentDistVec_le (matrixRow M i))
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : ZMod r₁ ↦ consecZeroRowLen2D M i)
      rw [maxConsecZeroRow2D_def, hi]; exact consecZeroLen1D_lt hM i
  · rw [strongApparentDistMatrixVar2_def]
    by_cases hM : matrixCol M = 0
    · have heps : epsMatrixCol2D M = 0 := Nat.eq_zero_of_le_zero
        (Finset.sup_le fun j _ ↦ by rw [congr_fun hM j, Pi.zero_apply, strongApparentDistVec_zero])
      simp [heps]
    · refine Nat.mul_le_mul (Finset.sup_le fun j _ ↦ strongApparentDistVec_le (matrixCol M j)) ?_
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j : ZMod r₂ ↦ consecZeroColLen2D M j)
      rw [maxConsecZeroCol2D_def, hj]; exact consecZeroLen1D_lt hM j

theorem strongApparentDistMatrix2D_congr [Zero R] [Zero S] [NeZero r₁] [NeZero r₂]
    {M₁ : ZMod r₁ × ZMod r₂ → R} {M₂ : ZMod r₁ × ZMod r₂ → S}
    (h : ∀ p : ZMod r₁ × ZMod r₂, M₁ p = 0 ↔ M₂ p = 0) :
    strongApparentDistMatrix2D M₁ = strongApparentDistMatrix2D M₂ := by
  have hrow_sd : ∀ i : ZMod r₁,
      strongApparentDistVec (matrixRow M₁ i) = strongApparentDistVec (matrixRow M₂ i) :=
    fun i ↦ strongApparentDistVec_congr (fun j ↦ by simpa only [matrixRow_apply] using h (i, j))
  have hcol_sd : ∀ j : ZMod r₂,
      strongApparentDistVec (matrixCol M₁ j) = strongApparentDistVec (matrixCol M₂ j) :=
    fun j ↦ strongApparentDistVec_congr (fun i ↦ by simpa only [matrixCol_apply] using h (i, j))
  have hrow_zero : ∀ i : ZMod r₁, matrixRow M₁ i = 0 ↔ matrixRow M₂ i = 0 :=
    fun i ↦ by simp only [funext_iff, Pi.zero_apply, matrixRow_apply, h]
  have hcol_zero : ∀ j : ZMod r₂, matrixCol M₁ j = 0 ↔ matrixCol M₂ j = 0 :=
    fun j ↦ by simp only [funext_iff, Pi.zero_apply, matrixCol_apply, h]
  have hrow_len : ∀ i : ZMod r₁, consecZeroRowLen2D M₁ i = consecZeroRowLen2D M₂ i :=
    fun i ↦ consecZeroLen1D_congr hrow_zero i
  have hcol_len : ∀ j : ZMod r₂, consecZeroColLen2D M₁ j = consecZeroColLen2D M₂ j :=
    fun j ↦ consecZeroLen1D_congr hcol_zero j
  simp only [strongApparentDistMatrix2D_def, strongApparentDistMatrixVar1_def,
    strongApparentDistMatrixVar2_def, epsMatrixRow2D_def, epsMatrixCol2D_def,
    maxConsecZeroRow2D_def, maxConsecZeroCol2D_def, hrow_sd, hcol_sd, hrow_len, hcol_len]

end HypermatrixStrongApparentDistance

/-! ### 1D and 2D BCH / Camion weight bounds -/

section SpectralWeightBounds

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

/-- Lagrange annihilator lemma: if a weighted power sum $\sum_{i \in S} u_i x_i^j$ over distinct
points $x_i \in L$ with nonzero weights $u_i \ne 0$ vanishes for all $0 \le j < \delta$ and
$S \ne \emptyset$, then $|S| \ge \delta + 1$. -/
private lemma card_ge_add_one_of_power_sum_eq_zero {I : Type*}
    {S : Finset I} (hS : S.Nonempty) {u x : I → L}
    (hu : ∀ i ∈ S, u i ≠ 0) (hx : Set.InjOn x S)
    {δ : ℕ} (hsum : ∀ j < δ, ∑ i ∈ S, u i * (x i) ^ j = 0) :
    δ + 1 ≤ S.card := by
  classical
  rcases hS with ⟨i₀, hi₀⟩; let S' := S.erase i₀
  rw [(Finset.card_erase_add_one hi₀).symm, add_le_add_iff_right]
  by_contra hlt; push Not at hlt
  let P : L[X] := ∏ i ∈ S', (X - C (x i))
  have hdeg : P.natDegree = S'.card := by
    rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero (x i)]; simp
  have hP_eval_zero : ∀ i ∈ S', P.eval (x i) = 0 := fun i hi ↦ by
    rw [eval_prod, Finset.prod_eq_zero hi]; simp
  have hP_eval_ne : P.eval (x i₀) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]; intro i hi; rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun heq ↦ (Finset.mem_erase.mp hi).1 (hx hi₀ (Finset.mem_of_mem_erase hi) heq).symm
  have hlin : ∑ i ∈ S, u i * P.eval (x i) = 0 := by
    have hP_sum : ∀ y : L, P.eval y = ∑ j ∈ Finset.range δ, P.coeff j * y ^ j :=
      fun y ↦ eval_eq_sum_range' (lt_of_le_of_lt hdeg.le hlt) y
    simp_rw [hP_sum, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hrew : ∀ i ∈ S, u i * (P.coeff j * (x i) ^ j) = P.coeff j * (u i * (x i) ^ j) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hsum j (Finset.mem_range.mp hj), mul_zero]
  have hcollapse : ∑ i ∈ S, u i * P.eval (x i) = u i₀ * P.eval (x i₀) := by
    rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ S)]
    suffices ∑ i ∈ S', u i * P.eval (x i) = 0 by rw [this, add_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hP_eval_zero i hi, mul_zero]
  rw [hcollapse] at hlin; exact mul_ne_zero (hu i₀ hi₀) hP_eval_ne hlin

/-- **1D BCH weight bound**: for any $f \in F(r)$ and primitive $r$-th root of unity $\alpha \in L$,
if the discrete Fourier transform $v(a) = f(\alpha^a)$ is nonzero and vanishes on $k$ consecutive
exponents $b, b + 1, \dots, b + k - 1$ modulo $r$, then $\omega(f) \ge k + 1$. -/
theorem add_one_le_hammingWeight1D_of_consec_evalAtRoot1D_eq_zero [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) {f : CyclicGroupAlg F r}
    (hf : (fun a : ZMod r ↦ evalAtRoot1D f α a) ≠ 0)
    {b : ZMod r} {k : ℕ} (hzero : ∀ j < k, evalAtRoot1D f α (b + (j : ZMod r)) = 0) :
    k + 1 ≤ hammingWeight1D f := by
  classical
  let S : Finset (ZMod r) := Finset.univ.filter (fun i : ZMod r ↦ coeffVec1D f i ≠ 0)
  rw [hammingWeight1D_def]; change k + 1 ≤ S.card
  let S' : Finset (ZMod r) :=
    Finset.univ.filter (fun i : ZMod r ↦ algebraMap F L (f.coeff i) ≠ 0)
  have hS'_sub : S' ⊆ S := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, fun h0 ↦ hi.2 (by rw [← coeffVec1D_apply, h0, map_zero])⟩
  have hS'_nonempty : S'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf; ext a; rw [evalAtRoot1D_def, Pi.zero_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : algebraMap F L (f.coeff i) = 0 := by
      by_contra hne; have : i ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    simp [hi0]
  refine le_trans ?_ (Finset.card_le_card hS'_sub)
  let u : ZMod r → L := fun i ↦ algebraMap F L (f.coeff i) * zmodPow α (i * b)
  let x : ZMod r → L := fun i ↦ zmodPow α i
  have hu : ∀ i ∈ S', u i ≠ 0 := fun i hi ↦ by
    dsimp [u]; rw [zmodPow_def]
    exact mul_ne_zero (Finset.mem_filter.mp hi).2 (pow_ne_zero _ (hα.ne_zero (NeZero.ne r)))
  have hx : Set.InjOn x S' := fun i₁ _ i₂ _ h12 ↦ by
    dsimp [x] at h12; rw [zmodPow_def, zmodPow_def] at h12
    exact ZMod.val_injective r (hα.pow_inj i₁.val_lt i₂.val_lt h12)
  have hsum : ∀ j < k, ∑ i ∈ S', u i * (x i) ^ j = 0 := by
    intro j hj; have h0 := hzero j hj; rw [evalAtRoot1D_def] at h0
    have hterm : ∀ i : ZMod r,
        algebraMap F L (f.coeff i) * zmodPow α (i * (b + (j : ZMod r))) = u i * (x i) ^ j := by
      intro i; dsimp [u, x]
      rw [mul_add, zmodPow_add hα.pow_eq_one, zmodPow_pow_nat hα.pow_eq_one, mul_assoc]
    simp_rw [hterm] at h0; rw [← h0]
    refine Finset.sum_subset (Finset.subset_univ S') fun i _ hi_not ↦ ?_
    have hi0 : algebraMap F L (f.coeff i) = 0 := by
      by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [u, hi0]
  exact card_ge_add_one_of_power_sum_eq_zero hS'_nonempty hu hx hsum

/-- **1D spectral weight bound (Section 3, line 178)**:
for any $f \in F(r)$ and $\alpha \in U_r$, $\omega(f) \ge sd^*(\varphi_{\alpha, f})$. -/
theorem strongApparentDistVec_dft1D_le_hammingWeight1D [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (f : CyclicGroupAlg F r) :
    strongApparentDistVec (coeffVec1D (dft1D α f)) ≤ hammingWeight1D f := by
  classical
  have hv_eq : coeffVec1D (dft1D α f) = fun a : ZMod r ↦ evalAtRoot1D f α a :=
    _root_.funext (coeffVec1D_dft1D α f)
  rw [hv_eq]; by_cases hf : (fun a : ZMod r ↦ evalAtRoot1D f α a) = 0
  · rw [hf, strongApparentDistVec_zero]; exact Nat.zero_le _
  · rw [strongApparentDistVec_of_ne_zero hf, Finset.sup_le_iff]
    exact fun b _ ↦ add_one_le_hammingWeight1D_of_consec_evalAtRoot1D_eq_zero hα hf
      (fun _ hj ↦ apply_add_eq_zero_of_lt_consecZeroLen1D hj)

/-- Column slice $f_{\bullet, j} = \sum_{i \in \mathbb{Z}_{r_1}} f_{i, j} X^i \in F(r_1)$ of
$f \in F(r_1, r_2)$ at $j \in \mathbb{Z}_{r_2}$. -/
noncomputable def sliceCol1D [NeZero r₁]
    (f : AbelianGroupAlg F r₁ r₂) (j : ZMod r₂) : CyclicGroupAlg F r₁ :=
  ofCoeffVec1D (fun i ↦ f.coeff (i, j))

/-- Defining equation for `sliceCol1D`. -/
theorem sliceCol1D_def [NeZero r₁] (f : AbelianGroupAlg F r₁ r₂) (j : ZMod r₂) :
    sliceCol1D f j = ofCoeffVec1D (fun i ↦ f.coeff (i, j)) := (rfl)

@[simp]
theorem coeff_sliceCol1D [NeZero r₁]
    (f : AbelianGroupAlg F r₁ r₂) (j : ZMod r₂) (i : ZMod r₁) :
    (sliceCol1D f j).coeff i = f.coeff (i, j) := coeff_ofCoeffVec1D _ i

/-- Row slice $f_{i, \bullet} = \sum_{j \in \mathbb{Z}_{r_2}} f_{i, j} Y^j \in F(r_2)$ of
$f \in F(r_1, r_2)$ at $i \in \mathbb{Z}_{r_1}$. -/
noncomputable def sliceRow1D [NeZero r₂]
    (f : AbelianGroupAlg F r₁ r₂) (i : ZMod r₁) : CyclicGroupAlg F r₂ :=
  ofCoeffVec1D (fun j ↦ f.coeff (i, j))

/-- Defining equation for `sliceRow1D`. -/
theorem sliceRow1D_def [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂) (i : ZMod r₁) :
    sliceRow1D f i = ofCoeffVec1D (fun j ↦ f.coeff (i, j)) := (rfl)

@[simp]
theorem coeff_sliceRow1D [NeZero r₂]
    (f : AbelianGroupAlg F r₁ r₂) (i : ZMod r₁) (j : ZMod r₂) :
    (sliceRow1D f i).coeff j = f.coeff (i, j) := coeff_ofCoeffVec1D _ j

theorem hammingWeight2D_eq_sum_sliceCol1D [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂) :
    hammingWeight2D f = ∑ j : ZMod r₂, hammingWeight1D (sliceCol1D f j) := by
  classical
  simp only [hammingWeight2D_def, hammingWeight1D_def, hammingNorm, coeffVec1D_apply,
    coeffMatrix2D_apply, coeff_sliceCol1D, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_prod_type_right _

theorem hammingWeight2D_eq_sum_sliceRow1D [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂) :
    hammingWeight2D f = ∑ i : ZMod r₁, hammingWeight1D (sliceRow1D f i) := by
  classical
  simp only [hammingWeight2D_def, hammingWeight1D_def, hammingNorm, coeffVec1D_apply,
    coeffMatrix2D_apply, coeff_sliceRow1D, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_prod_type _

theorem strongApparentDistMatrixVar1_dft2D_le_hammingWeight2D [NeZero r₁] [NeZero r₂]
    {αp : L × L} (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (f : AbelianGroupAlg F r₁ r₂) :
    strongApparentDistMatrixVar1 (coeffMatrix2D (dft2D αp f)) ≤ hammingWeight2D f := by
  classical
  let M := coeffMatrix2D (dft2D αp f)
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : ZMod r₁ ↦ strongApparentDistVec (matrixRow M i))
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : ZMod r₁ ↦ consecZeroRowLen2D M i)
  change (Finset.univ.sup fun i : ZMod r₁ ↦ strongApparentDistVec (matrixRow M i)) *
    ((Finset.univ.sup fun i : ZMod r₁ ↦ consecZeroRowLen2D M i) + 1) ≤ hammingWeight2D f
  rw [ha₀, ha₁]
  by_cases hrow₀ : matrixRow M a₀ = 0
  · simp [hrow₀]
  · let h : ZMod r₁ → CyclicGroupAlg L r₂ := fun a ↦
      ofCoeffVec1D (fun j ↦ evalAtRoot1D (sliceCol1D f j) αp.1 a)
    have heval_h : ∀ (a : ZMod r₁) (b : ZMod r₂), evalAtRoot1D (h a) αp.2 b = matrixRow M a b := by
      intro a b
      simp only [M, evalAtRoot1D_def, matrixRow_apply, coeffMatrix2D_dft2D, evalAtRoot2D_def,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [h]; rw [coeff_ofCoeffVec1D, evalAtRoot1D_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [coeff_sliceCol1D]
    have hdft_h : ∀ a : ZMod r₁, coeffVec1D (dft1D αp.2 (h a)) = matrixRow M a :=
      fun a ↦ _root_.funext fun b ↦ by rw [coeffVec1D_dft1D, heval_h]
    have h_a0_wt : strongApparentDistVec (matrixRow M a₀) ≤ hammingWeight1D (h a₀) := by
      rw [← hdft_h a₀]; exact strongApparentDistVec_dft1D_le_hammingWeight1D hα.snd (h a₀)
    set k := consecZeroRowLen2D M a₁
    have h_at_zero : ∀ t < k, h (a₁ + (t : ZMod r₁)) = 0 := by
      intro t ht; have hrow_t : matrixRow M (a₁ + (t : ZMod r₁)) = 0 :=
        apply_add_eq_zero_of_lt_consecZeroLen1D ht
      by_contra hne
      let S := Finset.univ.filter (fun j : ZMod r₂ ↦ (h (a₁ + (t : ZMod r₁))).coeff j ≠ 0)
      have hS_ne : S.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hne; ext j
        by_contra hj; have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      have hpow : ∀ m < r₂,
          ∑ j ∈ S, (h (a₁ + (t : ZMod r₁))).coeff j * (zmodPow αp.2 j) ^ m = 0 := by
        intro m _
        have hm : evalAtRoot1D (h (a₁ + (t : ZMod r₁))) αp.2 (m : ZMod r₂) = 0 := by
          rw [heval_h, hrow_t, Pi.zero_apply]
        rw [evalAtRoot1D_def] at hm
        have hrew : ∀ j : ZMod r₂,
            algebraMap L L ((h (a₁ + (t : ZMod r₁))).coeff j) *
              zmodPow αp.2 (j * (m : ZMod r₂)) =
            (h (a₁ + (t : ZMod r₁))).coeff j * (zmodPow αp.2 j) ^ m :=
          fun j ↦ by simp [zmodPow_pow_nat hα.snd.pow_eq_one]
        simp_rw [hrew] at hm; rw [← hm]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
        have hj0 : (h (a₁ + (t : ZMod r₁))).coeff j = 0 := by
          by_contra hne'; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩)
        simp [hj0]
      have hcard_ge := card_ge_add_one_of_power_sum_eq_zero hS_ne
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun j₁ _ j₂ _ h12 ↦ by
          rw [zmodPow_def, zmodPow_def] at h12
          exact ZMod.val_injective r₂ (hα.snd.pow_inj j₁.val_lt j₂.val_lt h12)) hpow
      have hcard_le : S.card ≤ r₂ := by simpa [ZMod.card] using Finset.card_le_univ S
      omega
    let supp_a₀ := Finset.univ.filter (fun j : ZMod r₂ ↦ coeffVec1D (h a₀) j ≠ 0)
    have hcard_supp : supp_a₀.card = hammingWeight1D (h a₀) := by rw [hammingWeight1D_def]; rfl
    have hslice_wt : ∀ j ∈ supp_a₀, k + 1 ≤ hammingWeight1D (sliceCol1D f j) := by
      intro j hj
      have hj_ne : (h a₀).coeff j ≠ 0 := by
        simpa [coeffVec1D_apply] using (Finset.mem_filter.mp hj).2
      dsimp [h] at hj_ne; rw [coeff_ofCoeffVec1D] at hj_ne
      have hdft_ne : (fun a : ZMod r₁ ↦ evalAtRoot1D (sliceCol1D f j) αp.1 a) ≠ 0 :=
        fun h0 ↦ hj_ne (congr_fun h0 a₀)
      refine add_one_le_hammingWeight1D_of_consec_evalAtRoot1D_eq_zero (b := a₁) hα.fst hdft_ne
        fun t ht ↦ ?_
      simpa [h] using congr_arg (fun g : CyclicGroupAlg L r₂ ↦ g.coeff j) (h_at_zero t ht)
    rw [hammingWeight2D_eq_sum_sliceCol1D]
    calc
      strongApparentDistVec (matrixRow M a₀) * (k + 1)
        ≤ hammingWeight1D (h a₀) * (k + 1) := Nat.mul_le_mul_right _ h_a0_wt
      _ = ∑ _j ∈ supp_a₀, (k + 1) := by rw [Finset.sum_const, hcard_supp, smul_eq_mul]
      _ ≤ ∑ j ∈ supp_a₀, hammingWeight1D (sliceCol1D f j) := Finset.sum_le_sum hslice_wt
      _ ≤ ∑ j : ZMod r₂, hammingWeight1D (sliceCol1D f j) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Coordinate swap on `AbelianGroupAlg F r₁ r₂` exchanging the two variables. -/
noncomputable def swapAbelianGroupAlg [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂) :
    AbelianGroupAlg F r₂ r₁ := ofCoeffMatrix2D (fun p ↦ f.coeff p.swap)

/-- Defining equation for `swapAbelianGroupAlg`. -/
theorem swapAbelianGroupAlg_def [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂) :
    swapAbelianGroupAlg f = ofCoeffMatrix2D (fun p ↦ f.coeff p.swap) := (rfl)

@[simp]
theorem coeff_swapAbelianGroupAlg [NeZero r₁] [NeZero r₂]
    (f : AbelianGroupAlg F r₁ r₂) (p : ZMod r₂ × ZMod r₁) :
    (swapAbelianGroupAlg f).coeff p = f.coeff p.swap := coeff_ofCoeffMatrix2D _ p

theorem hammingWeight2D_swapAbelianGroupAlg [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂) :
    hammingWeight2D (swapAbelianGroupAlg f) = hammingWeight2D f := by
  rw [hammingWeight2D_eq_sum_sliceCol1D, hammingWeight2D_eq_sum_sliceRow1D]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext j; simp

theorem evalAtRoot2D_swapAbelianGroupAlg [NeZero r₁] [NeZero r₂]
    (f : AbelianGroupAlg F r₁ r₂) (αp : L × L) (p : ZMod r₂ × ZMod r₁) :
    evalAtRoot2D (swapAbelianGroupAlg f) αp.swap p = evalAtRoot2D f αp p.swap := by
  rw [evalAtRoot2D_def, evalAtRoot2D_def]
  refine Fintype.sum_equiv (Equiv.prodComm (ZMod r₂) (ZMod r₁)) _ _ fun ij ↦ ?_
  simp only [coeff_swapAbelianGroupAlg, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring

theorem strongApparentDistMatrixVar2_dft2D_le_hammingWeight2D [NeZero r₁] [NeZero r₂]
    {αp : L × L} (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (f : AbelianGroupAlg F r₁ r₂) :
    strongApparentDistMatrixVar2 (coeffMatrix2D (dft2D αp f)) ≤ hammingWeight2D f := by
  have hα_swap : IsBivariatePrimitiveRoot r₂ r₁ αp.swap :=
    (isBivariatePrimitiveRoot_def r₂ r₁ αp.swap).mpr ⟨hα.snd, hα.fst⟩
  have h1 := strongApparentDistMatrixVar1_dft2D_le_hammingWeight2D hα_swap (swapAbelianGroupAlg f)
  rw [hammingWeight2D_swapAbelianGroupAlg] at h1
  have hrow_eq : matrixRow (coeffMatrix2D (dft2D αp.swap (swapAbelianGroupAlg f))) =
      matrixCol (coeffMatrix2D (dft2D αp f)) := by
    ext j i; simp [matrixRow_apply, matrixCol_apply, evalAtRoot2D_swapAbelianGroupAlg]
  have hvar : strongApparentDistMatrixVar1
      (coeffMatrix2D (dft2D αp.swap (swapAbelianGroupAlg f))) =
      strongApparentDistMatrixVar2 (coeffMatrix2D (dft2D αp f)) := by
    simp only [strongApparentDistMatrixVar1_def, strongApparentDistMatrixVar2_def,
      epsMatrixRow2D_def, epsMatrixCol2D_def, maxConsecZeroRow2D_def, maxConsecZeroCol2D_def,
      consecZeroRowLen2D_def, consecZeroColLen2D_def, hrow_eq]
  rwa [hvar] at h1

/-- **2D spectral weight bound (Section 3, line 178)**:
for any $f \in F(r_1, r_2)$ and $\hat\alpha \in U$,
$\omega(f) \ge sd^*(M(\varphi_{\hat\alpha, f}))$. -/
theorem strongApparentDistMatrix2D_dft2D_le_hammingWeight2D [NeZero r₁] [NeZero r₂]
    {αp : L × L} (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (f : AbelianGroupAlg F r₁ r₂) :
    strongApparentDistMatrix2D (coeffMatrix2D (dft2D αp f)) ≤ hammingWeight2D f := by
  rw [strongApparentDistMatrix2D_def, max_le_iff]
  exact ⟨strongApparentDistMatrixVar1_dft2D_le_hammingWeight2D hα f,
    strongApparentDistMatrixVar2_dft2D_le_hammingWeight2D hα f⟩

end SpectralWeightBounds

end Papers.arxiv_2402_04295
