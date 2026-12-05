module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.ArfClassification
public import Papers.arxiv_2403_10626.NormalSubspaces

/-!
# Parameter Reductions, Invariant Interpretations, and Normal-Form Congruence

This module establishes the unimodular parameter-reduction lemmas on the modulo-$4$ normal-form
multiplicities `(r, s, t, p, m)`, proves the linear-algebraic and Arf parameter interpretations,
and completes the characterization of modulo-$4$ congruence between normal forms for Seven and Ünal
(`arXiv:2403.10626v2`):

1. **Reduction of `p ≥ 3`** (`hasNormalFormMod4_of_three_le_p`,
   `exists_hasNormalFormMod4_p_le_two`): three `1 × 1` blocks `[2]` trade modulo `4` for one
   `[[0, 2], [2, 0]]` block and one `[2]` block, reducing `p` into `{0, 1, 2}` while preserving
   `p % 2` and `p = 0`.
2. **Reduction of `r ≥ 2`** (`hasNormalFormMod4_of_two_le_r`,
   `exists_hasNormalFormMod4_r_le_one`): two `[[2, 1], [1, 2]]` blocks trade modulo `4` for two
   hyperbolic `[[0, 1], [1, 0]]` blocks, reducing `r` into `{0, 1}` while preserving `r % 2` and
   `r + s`.
3. **Absorption of `r` when `p ≥ 1`** (`hasNormalFormMod4_of_one_le_p`,
   `hasNormalFormMod4_zero_r_of_one_le_p`): in the presence of a `[2]` block, `r` can be adjusted
   to any `r' ≤ r + s` (in particular `r' = 0`) with `s' = r + s - r'`.
4. **Symplectic-radical basis and parameter interpretations**
   (`isSymplecticRadicalBasis_mod4NormalFormInt`,
   `natCast_p_eq_finrank_quotient_of_hasNormalFormMod4`,
   `natCast_r_eq_zmod2Arf_of_hasNormalFormMod4`, `normalFormMod4_param_invariants`,
   `hasNormalFormMod4_param_invariants`): invariant expressions for `m`, `2 * t + p + m`,
   `p mod 2`, and `r mod 2 = Arf(q)` when `q(\overline{V}_0) = 0`.
5. **Congruence classification of normal forms** (`isMod4Congruent_iff_of_isNormalFormMod4`,
   `isMod4Congruent_iff_of_hasNormalFormMod4`): two even-diagonal symmetric matrices admitting
   modulo-$4$ normal forms are congruent modulo $4$ if and only if `m = m'` and their associated
   $\mathbb{F}_2$-quadratic forms are isometric.

## Main declarations

- `Papers.«arxiv-2403.10626».hasNormalFormMod4_of_three_le_p`,
  `Papers.«arxiv-2403.10626».HasNormalFormMod4.of_three_le_p`,
  `Papers.«arxiv-2403.10626».exists_hasNormalFormMod4_p_le_two`
- `Papers.«arxiv-2403.10626».hasNormalFormMod4_of_two_le_r`,
  `Papers.«arxiv-2403.10626».HasNormalFormMod4.of_two_le_r`,
  `Papers.«arxiv-2403.10626».exists_hasNormalFormMod4_r_le_one`
- `Papers.«arxiv-2403.10626».hasNormalFormMod4_of_one_le_p`,
  `Papers.«arxiv-2403.10626».HasNormalFormMod4.of_one_le_p`,
  `Papers.«arxiv-2403.10626».hasNormalFormMod4_zero_r_of_one_le_p`
- `Papers.«arxiv-2403.10626».rank_mod2Map_of_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».one_le_finrank_subspaceV00Bar_iff`,
  `Papers.«arxiv-2403.10626».finrank_quotient_subspaceV0Bar_subspaceV00Bar_le_one`,
  `Papers.«arxiv-2403.10626».finrank_quotient_subspaceV0Bar_subspaceV00Bar_eq_one_iff`,
  `Papers.«arxiv-2403.10626».finrank_quotient_subspaceV0Bar_subspaceV000Bar_eq`,
  `Papers.«arxiv-2403.10626».isSymplecticRadicalBasis_mod4NormalFormInt`,
  `Papers.«arxiv-2403.10626».natCast_p_eq_finrank_quotient_of_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».natCast_r_eq_zmod2Arf_of_hasNormalFormMod4`,
  `Papers.«arxiv-2403.10626».normalFormMod4_param_invariants`,
  `Papers.«arxiv-2403.10626».hasNormalFormMod4_param_invariants`
- `Papers.«arxiv-2403.10626».isMod4Congruent_iff_of_isNormalFormMod4`,
  `Papers.«arxiv-2403.10626».isMod4Congruent_iff_of_hasNormalFormMod4`

## Source correspondence

- `lem:p`, `lem:r`, `lem:p-r`, `lem:q-V0`, `lem:mod4-unique`, `lem:normal-conj`: Lemmas 2.3, 2.4,
  2.5, 2.7 (parts (iv)–(v)), 2.8, and 2.9 of `arXiv:2403.10626v2` (re-exporting Lemma 2.6 and
  Lemma 2.7 parts (i)–(iii), (vi) from `NormalSubspaces`).
-/

public section

open Matrix

namespace Papers.arxiv_2403_10626

/-! ### 1. Heterogeneous Block-Congruence Helpers -/

section BlockCongrHelpers

private theorem isCongruentInt_submatrix_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) : IsCongruentInt A (A.submatrix σ σ) := by
  let P : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix σ.symm id
  refine ⟨P, isUnimodular_submatrix_one σ.symm, ?_⟩
  ext i j
  simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk
      have hne : σ.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · intro l _ hl
    have hne : σ.symm l ≠ j := fun h ↦ hl (by rw [← h, Equiv.apply_symm_apply])
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ _) hj

private theorem isCongruentInt_submatrix_equiv {m n : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (h : m = n) (e : Fin n ≃ Fin m) :
    IsCongruentInt (B.submatrix e e) (B.submatrix (finCongr h.symm) (finCongr h.symm)) := by
  let σ : Equiv.Perm (Fin n) := (finCongr h.symm).trans e.symm
  have hsub : (B.submatrix e e).submatrix σ σ =
      B.submatrix (finCongr h.symm) (finCongr h.symm) := by
    ext i j; simp [σ]
  rw [← hsub]
  exact isCongruentInt_submatrix_perm (B.submatrix e e) σ

private theorem isMod4Congruent_diagJoin_comm {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ) :
    IsMod4Congruent (diagJoin M₁ M₂)
      ((diagJoin M₂ M₁).submatrix (finCongr (Nat.add_comm m₁ m₂))
        (finCongr (Nat.add_comm m₁ m₂))) := by
  let e : Fin (m₁ + m₂) ≃ Fin (m₂ + m₁) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m₁) (Fin m₂)).trans finSumFinEquiv)
  have he : (diagJoin M₂ M₁).submatrix e e = diagJoin M₁ M₂ := by
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
    rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
    cases si <;> cases sj <;> simp [e, diagJoin_def]
  rw [← he]
  exact (isCongruentInt_submatrix_equiv (diagJoin M₂ M₁) (Nat.add_comm m₂ m₁) e).isMod4Congruent

private def IsMod4CongrHet {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (N : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ h : m = n, IsMod4Congruent M (N.submatrix (finCongr h) (finCongr h))

private theorem IsMod4CongrHet.refl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsMod4CongrHet M M :=
  ⟨rfl, IsMod4Congruent.refl M⟩

private theorem IsMod4CongrHet.of_isMod4Congruent {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMod4Congruent M N) : IsMod4CongrHet M N :=
  ⟨rfl, by simpa using h⟩

private theorem IsMod4CongrHet.symm {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    {N : Matrix (Fin n) (Fin n) ℤ} (h : IsMod4CongrHet M N) : IsMod4CongrHet N M := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, by simpa using h.symm⟩

private theorem IsMod4CongrHet.trans {l m n : ℕ} {M₁ : Matrix (Fin l) (Fin l) ℤ}
    {M₂ : Matrix (Fin m) (Fin m) ℤ} {M₃ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsMod4CongrHet M₁ M₂) (h₂ : IsMod4CongrHet M₂ M₃) : IsMod4CongrHet M₁ M₃ := by
  obtain ⟨rfl, h₁⟩ := h₁
  obtain ⟨rfl, h₂⟩ := h₂
  simp only [finCongr_refl, Equiv.coe_refl, submatrix_id_id] at h₁ h₂
  exact ⟨rfl, h₁.trans h₂⟩

private theorem IsMod4CongrHet.diagJoin {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin m₁) ℤ} {N₁ : Matrix (Fin n₁) (Fin n₁) ℤ}
    {M₂ : Matrix (Fin m₂) (Fin m₂) ℤ} {N₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h₁ : IsMod4CongrHet M₁ N₁) (h₂ : IsMod4CongrHet M₂ N₂) :
    IsMod4CongrHet (Papers.arxiv_2403_10626.diagJoin M₁ M₂)
      (Papers.arxiv_2403_10626.diagJoin N₁ N₂) := by
  obtain ⟨rfl, h₁⟩ := h₁
  obtain ⟨rfl, h₂⟩ := h₂
  simp only [finCongr_refl, Equiv.coe_refl, submatrix_id_id] at h₁ h₂
  exact ⟨rfl, by simpa using h₁.diagJoin h₂⟩

private theorem isMod4CongrHet_diagJoin_assoc {m₁ m₂ m₃ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (M₃ : Matrix (Fin m₃) (Fin m₃) ℤ) :
    IsMod4CongrHet (diagJoin (diagJoin M₁ M₂) M₃) (diagJoin M₁ (diagJoin M₂ M₃)) :=
  ⟨Nat.add_assoc m₁ m₂ m₃, IsMod4Congruent.of_mod4Map_eq (by rw [← diagJoin_assoc])⟩

private theorem isMod4CongrHet_diagJoin_comm {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ) :
    IsMod4CongrHet (diagJoin M₁ M₂) (diagJoin M₂ M₁) :=
  ⟨Nat.add_comm m₁ m₂, isMod4Congruent_diagJoin_comm M₁ M₂⟩

private theorem isMod4CongrHet_diagJoin_zero_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsMod4CongrHet (diagJoin (0 : Matrix (Fin 0) (Fin 0) ℤ) M) M := by
  refine ⟨Nat.zero_add n, IsMod4Congruent.of_mod4Map_eq ?_⟩
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
  cases si with
  | inl i₀ => exact i₀.elim0
  | inr i₁ =>
    cases sj with
    | inl j₀ => exact j₀.elim0
    | inr j₁ =>
      simp only [mod4Map_apply, finSumFinEquiv_apply_right, diagJoin_apply_natAdd_natAdd,
        submatrix_apply, finCongr_apply]
      exact congr_arg Int.cast (by congr <;> exact Fin.ext (by simp))

private theorem isMod4CongrHet_diagJoin_zero_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsMod4CongrHet (diagJoin M (0 : Matrix (Fin 0) (Fin 0) ℤ)) M :=
  (isMod4CongrHet_diagJoin_comm M 0).trans (isMod4CongrHet_diagJoin_zero_left M)

private theorem isMod4CongrHet_repeatBlock2_one (B : Matrix (Fin 2) (Fin 2) ℤ) :
    IsMod4CongrHet (repeatBlock2 1 B) B :=
  isMod4CongrHet_diagJoin_zero_left B

private theorem isMod4CongrHet_repeatBlock2_add (k₁ k₂ : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    IsMod4CongrHet (repeatBlock2 (k₁ + k₂) B)
      (diagJoin (repeatBlock2 k₁ B) (repeatBlock2 k₂ B)) := by
  induction k₂ with
  | zero => exact (isMod4CongrHet_diagJoin_zero_right (repeatBlock2 k₁ B)).symm
  | succ k₂ ih =>
    change IsMod4CongrHet (diagJoin (repeatBlock2 (k₁ + k₂) B) B)
      (diagJoin (repeatBlock2 k₁ B) (diagJoin (repeatBlock2 k₂ B) B))
    exact (ih.diagJoin (.refl B)).trans (isMod4CongrHet_diagJoin_assoc _ _ _)

private theorem isMod4CongrHet_pull_third {m₁ m₂ m₃ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin m₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin m₂) ℤ)
    (M₃ : Matrix (Fin m₃) (Fin m₃) ℤ) :
    IsMod4CongrHet (diagJoin M₁ (diagJoin M₂ M₃)) (diagJoin (diagJoin M₁ M₃) M₂) :=
  ((IsMod4CongrHet.refl M₁).diagJoin (isMod4CongrHet_diagJoin_comm M₂ M₃)).trans
    (isMod4CongrHet_diagJoin_assoc M₁ M₃ M₂).symm

private theorem hasNormalFormMod4_of_isMod4CongrHet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m r' s' t' p' m' : ℕ} (hNF : HasNormalFormMod4 A r s t p m)
    (hhet : IsMod4CongrHet (mod4NormalFormInt r s t p m) (mod4NormalFormInt r' s' t' p' m')) :
    HasNormalFormMod4 A r' s' t' p' m' := by
  obtain ⟨hn, hcong⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF
  obtain ⟨hsz, hcong'⟩ := hhet
  refine hasNormalFormMod4_iff_isMod4Congruent.mpr ⟨hsz.symm.trans hn, hcong.trans ?_⟩
  subst hn; simpa using hcong'

end BlockCongrHelpers

/-! ### 2. Reduction of `p ≥ 3` -/

section ReduceP

private def tripleTwoRedMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 1], ![1, 1, 1], ![0, 1, 1]]

private theorem isMod4Congruent_repeatBlock1_three :
    IsMod4Congruent (repeatBlock1 3 2) (diagJoin block020Int (repeatBlock1 1 2)) := by
  have hdet : tripleTwoRedMatrix.det = 1 := by decide
  have hmod : mod4Map (tripleTwoRedMatrixᵀ * repeatBlock1 3 2 * tripleTwoRedMatrix) =
      mod4Map (diagJoin block020Int (repeatBlock1 1 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact ⟨tripleTwoRedMatrix, Or.inl hdet, hmod⟩

private theorem isMod4CongrHet_three_le_p (r s t p m : ℕ) (hp : 3 ≤ p) :
    IsMod4CongrHet (mod4NormalFormInt r s t p m)
      (mod4NormalFormInt r s (t + 1) (p - 2) m) := by
  set k := p - 3
  have hp_eq : p = 3 + k := by omega
  have hp2_eq : p - 2 = 1 + k := by omega
  rw [hp2_eq, hp_eq]
  set L := diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int)
  set T := repeatBlock2 t block020Int
  have hmid : IsMod4CongrHet (diagJoin T (repeatBlock1 (3 + k) 2))
      (diagJoin (repeatBlock2 (t + 1) block020Int) (repeatBlock1 (1 + k) 2)) := by
    rw [← diagJoin_repeatBlock1 3 k 2, ← diagJoin_repeatBlock1 1 k 2, repeatBlock2_succ]
    exact ((IsMod4CongrHet.refl T).diagJoin
      (((IsMod4CongrHet.of_isMod4Congruent isMod4Congruent_repeatBlock1_three).diagJoin
        (.refl (repeatBlock1 k 2))).trans
        (isMod4CongrHet_diagJoin_assoc block020Int (repeatBlock1 1 2) (repeatBlock1 k 2)))).trans
      (isMod4CongrHet_diagJoin_assoc T block020Int
        (diagJoin (repeatBlock1 1 2) (repeatBlock1 k 2))).symm
  have hcore : IsMod4CongrHet (diagJoin (diagJoin L T) (repeatBlock1 (3 + k) 2))
      (diagJoin (diagJoin L (repeatBlock2 (t + 1) block020Int)) (repeatBlock1 (1 + k) 2)) :=
    (isMod4CongrHet_diagJoin_assoc L T _).trans
      (((IsMod4CongrHet.refl L).diagJoin hmid).trans
        (isMod4CongrHet_diagJoin_assoc L (repeatBlock2 (t + 1) block020Int) _).symm)
  exact hcore.diagJoin (.refl (repeatBlock1 m 0))

/-- If `A` has modulo-`4` normal form `(r, s, t, p, m)` with `3 ≤ p`, then `A` also admits
modulo-`4` normal form `(r, s, t + 1, p - 2, m)`. -/
theorem HasNormalFormMod4.of_three_le_p {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) (hp : 3 ≤ p) :
    HasNormalFormMod4 A r s (t + 1) (p - 2) m :=
  hasNormalFormMod4_of_isMod4CongrHet hNF (isMod4CongrHet_three_le_p r s t p m hp)

/-- If `A` is in modulo-`4` normal form `(r, s, t, p, m)` with `3 ≤ p`, then `A` admits modulo-`4`
normal form `(r, s, t + 1, p - 2, m)`. -/
theorem hasNormalFormMod4_of_three_le_p {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) (hp : 3 ≤ p) :
    HasNormalFormMod4 A r s (t + 1) (p - 2) m :=
  hNF.hasNormalFormMod4.of_three_le_p hp

/-- Every matrix `A` admitting modulo-`4` normal form `(r, s, t, p, m)` admits a modulo-`4` normal
form `(r, s, t', p', m)` with `p' ≤ 2`, preserving `p' % 2 = p % 2` and `p = 0 ↔ p' = 0`. -/
theorem exists_hasNormalFormMod4_p_le_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} :
    HasNormalFormMod4 A r s t p m →
      ∃ t' p' : ℕ,
        p' ≤ 2 ∧ p' % 2 = p % 2 ∧ (p = 0 ↔ p' = 0) ∧ HasNormalFormMod4 A r s t' p' m := by
  induction p using Nat.strong_induction_on generalizing t with
  | _ p ih =>
    intro hNF
    by_cases hp : p ≤ 2
    · exact ⟨t, p, hp, rfl, Iff.rfl, hNF⟩
    · have hp3 : 3 ≤ p := by omega
      obtain ⟨t', p', hp'2, hmod, hzero, hNF'⟩ := ih (p - 2) (by omega) (hNF.of_three_le_p hp3)
      have hp_ne : p ≠ 0 := by omega
      have hp2_ne : p - 2 ≠ 0 := by omega
      have hp'_ne : p' ≠ 0 := fun h0 ↦ hp2_ne (hzero.mpr h0)
      exact ⟨t', p', hp'2, by omega, ⟨fun h0 ↦ absurd h0 hp_ne, fun h0 ↦ absurd h0 hp'_ne⟩, hNF'⟩

end ReduceP

/-! ### 3. Reduction of `r ≥ 2` -/

section ReduceR

private def pair212RedMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 1, 2, 2], ![0, 1, -1, 1], ![0, 0, 1, 1], ![1, 1, 2, 3]]

private theorem isMod4Congruent_block212Int_pair :
    IsMod4Congruent (diagJoin block212Int block212Int) (diagJoin block010Int block010Int) := by
  have hdet : pair212RedMatrix.det = 1 := by decide
  have hmod : mod4Map (pair212RedMatrixᵀ * diagJoin block212Int block212Int * pair212RedMatrix) =
      mod4Map (diagJoin block010Int block010Int) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact ⟨pair212RedMatrix, Or.inl hdet, hmod⟩

private theorem isMod4CongrHet_repeatBlock2_two_block212 :
    IsMod4CongrHet (repeatBlock2 2 block212Int) (repeatBlock2 2 block010Int) := by
  have h212 : IsMod4CongrHet (repeatBlock2 2 block212Int) (diagJoin block212Int block212Int) :=
    (isMod4CongrHet_repeatBlock2_one block212Int).diagJoin (.refl block212Int)
  have h010 : IsMod4CongrHet (repeatBlock2 2 block010Int) (diagJoin block010Int block010Int) :=
    (isMod4CongrHet_repeatBlock2_one block010Int).diagJoin (.refl block010Int)
  exact h212.trans
    ((IsMod4CongrHet.of_isMod4Congruent isMod4Congruent_block212Int_pair).trans h010.symm)

private theorem isMod4CongrHet_two_le_r (r s t p m : ℕ) (hr : 2 ≤ r) :
    IsMod4CongrHet (mod4NormalFormInt r s t p m)
      (mod4NormalFormInt (r - 2) (s + 2) t p m) := by
  set k := r - 2
  have hr_eq : r = k + 2 := by omega
  have hs_eq : s + 2 = 2 + s := by omega
  rw [hr_eq, hs_eq]
  have hL : IsMod4CongrHet
      (diagJoin (repeatBlock2 (k + 2) block212Int) (repeatBlock2 s block010Int))
      (diagJoin (repeatBlock2 k block212Int) (repeatBlock2 (2 + s) block010Int)) :=
    (((isMod4CongrHet_repeatBlock2_add k 2 block212Int).diagJoin
      (.refl (repeatBlock2 s block010Int))).trans
      (isMod4CongrHet_diagJoin_assoc _ _ _)).trans
      (((IsMod4CongrHet.refl (repeatBlock2 k block212Int)).diagJoin
        ((isMod4CongrHet_repeatBlock2_two_block212.diagJoin
          (.refl (repeatBlock2 s block010Int))).trans
          (isMod4CongrHet_repeatBlock2_add 2 s block010Int).symm)))
  exact ((hL.diagJoin (.refl (repeatBlock2 t block020Int))).diagJoin
    (.refl (repeatBlock1 p 2))).diagJoin (.refl (repeatBlock1 m 0))

/-- If `A` has modulo-`4` normal form `(r, s, t, p, m)` with `2 ≤ r`, then `A` also admits
modulo-`4` normal form `(r - 2, s + 2, t, p, m)`. -/
theorem HasNormalFormMod4.of_two_le_r {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) (hr : 2 ≤ r) :
    HasNormalFormMod4 A (r - 2) (s + 2) t p m :=
  hasNormalFormMod4_of_isMod4CongrHet hNF (isMod4CongrHet_two_le_r r s t p m hr)

/-- If `A` is in modulo-`4` normal form `(r, s, t, p, m)` with `2 ≤ r`, then `A` admits modulo-`4`
normal form `(r - 2, s + 2, t, p, m)`. -/
theorem hasNormalFormMod4_of_two_le_r {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) (hr : 2 ≤ r) :
    HasNormalFormMod4 A (r - 2) (s + 2) t p m :=
  hNF.hasNormalFormMod4.of_two_le_r hr

/-- Every matrix `A` admitting modulo-`4` normal form `(r, s, t, p, m)` admits a modulo-`4` normal
form `(r', s', t, p, m)` with `r' = 0 ∨ r' = 1`, `r' % 2 = r % 2`, and `r' + s' = r + s`. -/
theorem exists_hasNormalFormMod4_r_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} :
    HasNormalFormMod4 A r s t p m →
      ∃ r' s' : ℕ,
        (r' = 0 ∨ r' = 1) ∧ r' % 2 = r % 2 ∧ r' + s' = r + s ∧ HasNormalFormMod4 A r' s' t p m := by
  induction r using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    intro hNF
    by_cases hr : r ≤ 1
    · exact ⟨r, s, by omega, rfl, rfl, hNF⟩
    · have hr2 : 2 ≤ r := by omega
      obtain ⟨r', s', hr'1, hmod, hsum, hNF'⟩ := ih (r - 2) (by omega) (hNF.of_two_le_r hr2)
      exact ⟨r', s', hr'1, by omega, by omega, hNF'⟩

end ReduceR

/-! ### 4. Absorption of `r` When `1 ≤ p` -/

section AbsorbR

private def mixed212TwoRedMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 2], ![1, 1, 1]]

private theorem isMod4Congruent_block212_repeatBlock1 :
    IsMod4Congruent (diagJoin block212Int (repeatBlock1 1 2))
      (diagJoin block010Int (repeatBlock1 1 2)) := by
  have hdet : mixed212TwoRedMatrix.det = 1 := by decide
  have hmod : mod4Map (mixed212TwoRedMatrixᵀ * diagJoin block212Int (repeatBlock1 1 2) *
        mixed212TwoRedMatrix) =
      mod4Map (diagJoin block010Int (repeatBlock1 1 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact ⟨mixed212TwoRedMatrix, Or.inl hdet, hmod⟩

private theorem isMod4CongrHet_step_r_of_one_le_p (r s t k m : ℕ) :
    IsMod4CongrHet (mod4NormalFormInt (r + 1) s t (1 + k) m)
      (mod4NormalFormInt r (1 + s) t (1 + k) m) := by
  set R₁ := repeatBlock2 r block212Int
  set S₀ := repeatBlock2 s block010Int
  set T₀ := repeatBlock2 t block020Int
  set M_mid := diagJoin S₀ T₀
  set P₁ := repeatBlock1 1 (2 : ℤ)
  set P_k := repeatBlock1 k (2 : ℤ)
  have hflat : ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
      IsMod4CongrHet
        (diagJoin (diagJoin (diagJoin (diagJoin R₁ B) S₀) T₀) (diagJoin P₁ P_k))
        (diagJoin R₁ (diagJoin (diagJoin (diagJoin B P₁) M_mid) P_k)) := fun B ↦ by
    have h1 : IsMod4CongrHet
        (diagJoin (diagJoin (diagJoin (diagJoin R₁ B) S₀) T₀) (diagJoin P₁ P_k))
        (diagJoin (diagJoin (diagJoin R₁ B) M_mid) (diagJoin P₁ P_k)) :=
      (isMod4CongrHet_diagJoin_assoc (diagJoin R₁ B) S₀ T₀).diagJoin (.refl (diagJoin P₁ P_k))
    have h2 : IsMod4CongrHet
        (diagJoin (diagJoin (diagJoin R₁ B) M_mid) (diagJoin P₁ P_k))
        (diagJoin R₁ (diagJoin B (diagJoin M_mid (diagJoin P₁ P_k)))) :=
      ((isMod4CongrHet_diagJoin_assoc R₁ B M_mid).diagJoin (.refl (diagJoin P₁ P_k))).trans
        ((isMod4CongrHet_diagJoin_assoc R₁ (diagJoin B M_mid) (diagJoin P₁ P_k)).trans
          ((IsMod4CongrHet.refl R₁).diagJoin
            (isMod4CongrHet_diagJoin_assoc B M_mid (diagJoin P₁ P_k))))
    have h3 : IsMod4CongrHet
        (diagJoin B (diagJoin M_mid (diagJoin P₁ P_k)))
        (diagJoin (diagJoin (diagJoin B P₁) M_mid) P_k) :=
      ((IsMod4CongrHet.refl B).diagJoin (isMod4CongrHet_diagJoin_assoc M_mid P₁ P_k).symm).trans
        ((isMod4CongrHet_diagJoin_assoc B (diagJoin M_mid P₁) P_k).symm.trans
          ((isMod4CongrHet_pull_third B M_mid P₁).diagJoin (.refl P_k)))
    exact h1.trans (h2.trans ((IsMod4CongrHet.refl R₁).diagJoin h3))
  have hL : IsMod4CongrHet
      (diagJoin (diagJoin (diagJoin (diagJoin (repeatBlock2 (r + 1) block212Int) S₀) T₀)
        (repeatBlock1 (1 + k) 2)) (repeatBlock1 m 0))
      (diagJoin (diagJoin R₁ (diagJoin (diagJoin (diagJoin block212Int P₁) M_mid) P_k))
        (repeatBlock1 m 0)) := by
    rw [repeatBlock2_succ, ← diagJoin_repeatBlock1 1 k 2]
    exact (hflat block212Int).diagJoin (.refl (repeatBlock1 m 0))
  have hR : IsMod4CongrHet
      (diagJoin (diagJoin (diagJoin (diagJoin R₁ (repeatBlock2 (1 + s) block010Int)) T₀)
        (repeatBlock1 (1 + k) 2)) (repeatBlock1 m 0))
      (diagJoin (diagJoin R₁ (diagJoin (diagJoin (diagJoin block010Int P₁) M_mid) P_k))
        (repeatBlock1 m 0)) := by
    rw [← diagJoin_repeatBlock1 1 k 2]
    have hsplit : IsMod4CongrHet (repeatBlock2 (1 + s) block010Int)
        (diagJoin block010Int S₀) :=
      (isMod4CongrHet_repeatBlock2_add 1 s block010Int).trans
        ((isMod4CongrHet_repeatBlock2_one block010Int).diagJoin (.refl S₀))
    have hpre : IsMod4CongrHet
        (diagJoin R₁ (repeatBlock2 (1 + s) block010Int))
        (diagJoin (diagJoin R₁ block010Int) S₀) :=
      ((IsMod4CongrHet.refl R₁).diagJoin hsplit).trans
        (isMod4CongrHet_diagJoin_assoc R₁ block010Int S₀).symm
    exact (((hpre.diagJoin (.refl T₀)).diagJoin (.refl (diagJoin P₁ P_k))).trans
      (hflat block010Int)).diagJoin (.refl (repeatBlock1 m 0))
  have hmid : IsMod4CongrHet
      (diagJoin (diagJoin R₁ (diagJoin (diagJoin (diagJoin block212Int P₁) M_mid) P_k))
        (repeatBlock1 m 0))
      (diagJoin (diagJoin R₁ (diagJoin (diagJoin (diagJoin block010Int P₁) M_mid) P_k))
        (repeatBlock1 m 0)) :=
    ((IsMod4CongrHet.refl R₁).diagJoin
      (((IsMod4CongrHet.of_isMod4Congruent isMod4Congruent_block212_repeatBlock1).diagJoin
        (.refl M_mid)).diagJoin (.refl P_k))).diagJoin (.refl (repeatBlock1 m 0))
  exact hL.trans (hmid.trans hR.symm)

private theorem isMod4CongrHet_zero_r_of_one_le_p (r s t p m : ℕ) (hp : 1 ≤ p) :
    IsMod4CongrHet (mod4NormalFormInt r s t p m) (mod4NormalFormInt 0 (r + s) t p m) := by
  induction r generalizing s with
  | zero =>
    have hs : 0 + s = s := Nat.zero_add s
    rw [hs]
    exact IsMod4CongrHet.refl _
  | succ r ih =>
    have hp_eq : p = 1 + (p - 1) := by omega
    have hstep : IsMod4CongrHet (mod4NormalFormInt (r + 1) s t p m)
        (mod4NormalFormInt r (1 + s) t p m) := by
      rw [hp_eq]
      exact isMod4CongrHet_step_r_of_one_le_p r s t (p - 1) m
    have hsum : r + 1 + s = r + (1 + s) := by omega
    rw [hsum]
    exact hstep.trans (ih (1 + s))

/-- If `A` has modulo-`4` normal form `(r, s, t, p, m)` with `1 ≤ p`, then for every
`r' ≤ r + s`, `A` admits modulo-`4` normal form `(r', r + s - r', t, p, m)`. -/
theorem HasNormalFormMod4.of_one_le_p {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m r' : ℕ} (hNF : HasNormalFormMod4 A r s t p m) (hp : 1 ≤ p) (hr' : r' ≤ r + s) :
    HasNormalFormMod4 A r' (r + s - r') t p m := by
  have h1 := isMod4CongrHet_zero_r_of_one_le_p r s t p m hp
  have h2 := isMod4CongrHet_zero_r_of_one_le_p r' (r + s - r') t p m hp
  have hsum : r' + (r + s - r') = r + s := by omega
  rw [hsum] at h2
  exact hasNormalFormMod4_of_isMod4CongrHet hNF (h1.trans h2.symm)

/-- If `A` is in modulo-`4` normal form `(r, s, t, p, m)` with `1 ≤ p`, then for every
`r' ≤ r + s`, `A` admits modulo-`4` normal form `(r', r + s - r', t, p, m)`. -/
theorem hasNormalFormMod4_of_one_le_p {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m r' : ℕ} (hNF : IsNormalFormMod4 A r s t p m) (hp : 1 ≤ p) (hr' : r' ≤ r + s) :
    HasNormalFormMod4 A r' (r + s - r') t p m :=
  hNF.hasNormalFormMod4.of_one_le_p hp hr'

/-- In particular, if `A` admits modulo-`4` normal form `(r, s, t, p, m)` with `1 ≤ p`, then `A`
admits modulo-`4` normal form `(0, r + s, t, p, m)`. -/
theorem hasNormalFormMod4_zero_r_of_one_le_p {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) (hp : 1 ≤ p) :
    HasNormalFormMod4 A 0 (r + s) t p m := by
  simpa using hNF.of_one_le_p hp (Nat.zero_le (r + s))

end AbsorbR

/-! ### 5. Quotient Dimensions and Parameter Invariants -/

section ParameterInvariants

private theorem rank_mod2Map_mod4NormalFormInt (r s t p m : ℕ) :
    (mod2Map (mod4NormalFormInt r s t p m)).rank = 2 * (r + s) := by
  have hsym : (mod2Map (mod4NormalFormInt r s t p m)).IsSymm :=
    isSymm_mod2Map_of_isEvenDiagSymm (isEvenDiagSymm_mod4NormalFormInt r s t p m)
  let b := Pi.basisFun (ZMod 2) (Fin (2 * r + 2 * s + 2 * t + p + m))
  have hker : LinearMap.ker (Matrix.toLin b b (mod2Map (mod4NormalFormInt r s t p m))) =
      subspaceV0Bar (mod4NormalFormInt r s t p m) := by
    ext u
    rw [Matrix.toLin_eq_toLin', LinearMap.mem_ker, Matrix.toLin'_apply,
      mem_subspaceV0Bar_iff_mod2Bilin]
    constructor
    · intro hu w
      rw [mod2Bilin_apply, dotProduct_comm, ← Matrix.vecMul_transpose, hsym.eq,
        ← Matrix.dotProduct_mulVec, hu, dotProduct_zero]
    · intro hu
      ext i
      have hi := hu (Pi.single i 1)
      rw [mod2Bilin_apply, dotProduct_comm, ← Matrix.vecMul_transpose, hsym.eq,
        ← Matrix.dotProduct_mulVec, single_dotProduct, one_mul] at hi
      exact hi
  have hrk := Matrix.rank_eq_finrank_range_toLin (mod2Map (mod4NormalFormInt r s t p m)) b b
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin b b (mod2Map (mod4NormalFormInt r s t p m)))
  rw [← hrk, hker, finrank_subspaceV0Bar_of_isNormalFormMod4
    (isNormalFormMod4_mod4NormalFormInt r s t p m), Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  omega

/-- The modulo-`2` rank `Matrix.rank (mod2Map A)` equals `2 * (r + s)` for any matrix `A` admitting
modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem rank_mod2Map_of_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    (mod2Map A).rank = 2 * (r + s) := by
  obtain ⟨P, hP, hn, hmap⟩ := hNF
  have hmap2 : mod2Map (Pᵀ * A * P) =
      (mod2Map (mod4NormalFormInt r s t p m)).submatrix (finCongr hn.symm) (finCongr hn.symm) := by
    have h4 : mod4Map (Pᵀ * A * P) =
        mod4Map ((mod4NormalFormInt r s t p m).submatrix (finCongr hn.symm)
          (finCongr hn.symm)) := by
      simpa [mod4NormalForm_def] using hmap
    exact mod2Map_eq_of_mod4Map_eq h4
  have hdetP : IsUnit (mod2Map P).det := by
    rw [det_mod2Map]; rcases hP with h | h <;> simp [h]
  have hdetPt : IsUnit (mod2Map P)ᵀ.det := by
    rw [det_transpose]; exact hdetP
  have hrkP : (mod2Map (Pᵀ * A * P)).rank = (mod2Map A).rank := by
    rw [mod2Map_mul, mod2Map_mul, mod2Map_transpose,
      Matrix.rank_mul_eq_left_of_isUnit_det (mod2Map P) _ hdetP,
      Matrix.rank_mul_eq_right_of_isUnit_det (mod2Map P)ᵀ _ hdetPt]
  rw [← hrkP, hmap2, Matrix.rank_submatrix, rank_mod2Map_mod4NormalFormInt]

/-- The modulo-`2` rank `Matrix.rank (mod2Map A)` equals `2 * (r + s)` when
`IsNormalFormMod4 A r s t p m`. -/
theorem rank_mod2Map_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) :
    (mod2Map A).rank = 2 * (r + s) :=
  rank_mod2Map_of_hasNormalFormMod4 hNF.hasNormalFormMod4

/-- `1 ≤ finrank (subspaceV00Bar A hA)` holds if and only if `2 ≤ p` or `1 ≤ 2 * t + m`. -/
theorem one_le_finrank_subspaceV00Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    1 ≤ Module.finrank (ZMod 2) (subspaceV00Bar A hA) ↔ 2 ≤ p ∨ 1 ≤ 2 * t + m := by
  rw [finrank_subspaceV00Bar_of_hasNormalFormMod4 hA hNF]
  by_cases hp : p = 0
  · simp [hp]
  · simp [hp]; omega

private theorem finrank_quotient_comap_add {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {S T : Submodule K E} (hST : S ≤ T) :
    Module.finrank K (T ⧸ S.comap T.subtype) + Module.finrank K S = Module.finrank K T := by
  have hmap : (S.comap T.subtype).map T.subtype = S := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hST hx⟩, hx, rfl⟩⟩
  have hfin : Module.finrank K (S.comap T.subtype) = Module.finrank K S :=
    ((Submodule.equivMapOfInjective T.subtype T.injective_subtype
      (S.comap T.subtype)).finrank_eq).trans (by rw [hmap])
  rw [← hfin]
  exact Submodule.finrank_quotient_add_finrank (S.comap T.subtype)

/-- Exact dimension `if p = 0 then 0 else 1` of the quotient `subspaceV0Bar A / subspaceV00Bar A hA`
for any matrix admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem finrank_quotient_subspaceV0Bar_subspaceV00Bar_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2)
        (subspaceV0Bar A ⧸ (subspaceV00Bar A hA).comap (subspaceV0Bar A).subtype) =
      if p = 0 then 0 else 1 := by
  have hadd := finrank_quotient_comap_add (subspaceV00Bar_le_subspaceV0Bar A hA)
  rw [finrank_subspaceV00Bar_of_hasNormalFormMod4 hA hNF,
    finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF] at hadd
  by_cases hp : p = 0
  · simp_all
  · simp_all; omega

/-- The quotient `subspaceV0Bar A / subspaceV00Bar A hA` has `ZMod 2`-dimension at most `1`. -/
theorem finrank_quotient_subspaceV0Bar_subspaceV00Bar_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2)
      (subspaceV0Bar A ⧸ (subspaceV00Bar A hA).comap (subspaceV0Bar A).subtype) ≤ 1 := by
  rw [finrank_quotient_subspaceV0Bar_subspaceV00Bar_eq hA hNF]
  split_ifs <;> omega

/-- The quotient `subspaceV0Bar A / subspaceV00Bar A hA` has `ZMod 2`-dimension `1` if and only if
`1 ≤ p`. -/
theorem finrank_quotient_subspaceV0Bar_subspaceV00Bar_eq_one_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A) {r s t p m : ℕ}
    (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2)
        (subspaceV0Bar A ⧸ (subspaceV00Bar A hA).comap (subspaceV0Bar A).subtype) = 1 ↔
      1 ≤ p := by
  rw [finrank_quotient_subspaceV0Bar_subspaceV00Bar_eq hA hNF]
  by_cases hp : p = 0
  · simp [hp]
  · simp [hp]; omega

/-- Exact dimension `2 * t + p` of the quotient `subspaceV0Bar A / subspaceV000Bar A` for any matrix
admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem finrank_quotient_subspaceV0Bar_subspaceV000Bar_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    Module.finrank (ZMod 2)
        (subspaceV0Bar A ⧸ (subspaceV000Bar A).comap (subspaceV0Bar A).subtype) =
      2 * t + p := by
  have hadd := finrank_quotient_comap_add (subspaceV000Bar_le_subspaceV0Bar A)
  rw [finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF,
    finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF] at hadd
  omega

private def normalFormCoordEquiv (r s t p m : ℕ) :
    ((Fin (r + s) ⊕ Fin (r + s)) ⊕ Fin (2 * t + p + m)) ≃
      Fin (2 * r + 2 * s + 2 * t + p + m) where
  toFun
    | .inl (.inl i) => ⟨2 * i.val, by omega⟩
    | .inl (.inr i) => ⟨2 * i.val + 1, by omega⟩
    | .inr l => ⟨2 * r + 2 * s + l.val, by omega⟩
  invFun x :=
    if hx : x.val < 2 * r + 2 * s then
      if x.val % 2 = 0 then .inl (.inl ⟨x.val / 2, by omega⟩)
      else .inl (.inr ⟨x.val / 2, by omega⟩)
    else .inr ⟨x.val - (2 * r + 2 * s), by omega⟩
  left_inv u := by
    rcases u with (i | i) | l
    · have hx : 2 * i.val < 2 * r + 2 * s := by omega
      have hm : (2 * i.val) % 2 = 0 := by omega
      simp only [hx, hm, dite_true, ite_true]
      exact congr_arg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · have hx : 2 * i.val + 1 < 2 * r + 2 * s := by omega
      have hm : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [hx, hm, dite_true, ite_false]
      exact congr_arg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
    · have hx : ¬ (2 * r + 2 * s + l.val < 2 * r + 2 * s) := by omega
      simp only [hx, dite_false]
      exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv x := by
    by_cases hx : x.val < 2 * r + 2 * s
    · by_cases hm : x.val % 2 = 0 <;> simp only [hx, hm, dite_true, ite_true, ite_false] <;>
        exact Fin.ext (by dsimp; omega)
    · simp only [hx, dite_false]
      exact Fin.ext (by dsimp; omega)

private theorem mod2Bilin_mod4NormalFormInt_pair (r s t p m : ℕ) (i j : Fin (r + s))
    (a b : Fin 2) :
    mod2Bilin (mod4NormalFormInt r s t p m)
      (Pi.single ⟨2 * i.val + a.val, by omega⟩ 1)
      (Pi.single ⟨2 * j.val + b.val, by omega⟩ 1) =
      if i = j then (if a = b then 0 else 1) else 0 := by
  rw [mod2Bilin_apply, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
    mod2Map_apply, mod4NormalFormInt_def]
  have hi : 2 * i.val + a.val < 2 * r + 2 * s := by omega
  have hj : 2 * j.val + b.val < 2 * r + 2 * s := by omega
  have hcast : ∀ M₁ : Matrix (Fin (2 * r + 2 * s)) (Fin (2 * r + 2 * s)) ℤ,
      diagJoin (diagJoin (diagJoin M₁ (repeatBlock2 t block020Int)) (repeatBlock1 p 2))
        (repeatBlock1 m 0) ⟨2 * i.val + a.val, by omega⟩ ⟨2 * j.val + b.val, by omega⟩ =
      M₁ ⟨2 * i.val + a.val, hi⟩ ⟨2 * j.val + b.val, hj⟩ := fun M₁ ↦ by
    have hidx : ∀ (k : ℕ) (hk : k < 2 * r + 2 * s) (hk' : k < 2 * r + 2 * s + 2 * t + p + m),
        (⟨k, hk'⟩ : Fin (2 * r + 2 * s + 2 * t + p + m)) =
          Fin.castAdd m (Fin.castAdd p (Fin.castAdd (2 * t) ⟨k, hk⟩)) := fun _ _ _ ↦ rfl
    rw [hidx _ hi, hidx _ hj]
    simp only [diagJoin_apply_castAdd_castAdd]
  rw [hcast]
  by_cases hir : i.val < r <;> by_cases hjr : j.val < r
  · have hji : (⟨2 * j.val + b.val, hj⟩ : Fin (2 * r + 2 * s)) =
        Fin.castAdd (2 * s) (block2Idx ⟨j.val, hjr⟩ b) := rfl
    have hii : (⟨2 * i.val + a.val, hi⟩ : Fin (2 * r + 2 * s)) =
        Fin.castAdd (2 * s) (block2Idx ⟨i.val, hir⟩ a) := rfl
    rw [hji, hii, diagJoin_apply_castAdd_castAdd]
    by_cases hij : i = j
    · subst hij
      rw [repeatBlock2_block2Idx_same, ite_eq_left rfl, block212Int_apply]
      fin_cases a <;> fin_cases b <;> decide
    · have hne : (⟨i.val, hir⟩ : Fin r) ≠ ⟨j.val, hjr⟩ := fun h ↦ by
        have hv := congr_arg Fin.val h
        exact hij (Fin.ext hv)
      rw [repeatBlock2_block2Idx_of_ne _ hne, ite_eq_right hij, Int.cast_zero]
  · have hii : (⟨2 * i.val + a.val, hi⟩ : Fin (2 * r + 2 * s)) =
        Fin.castAdd (2 * s) ⟨2 * i.val + a.val, by omega⟩ := rfl
    have hji : (⟨2 * j.val + b.val, hj⟩ : Fin (2 * r + 2 * s)) =
        Fin.natAdd (2 * r) ⟨2 * (j.val - r) + b.val, by omega⟩ := Fin.ext (by dsimp; omega)
    have hij : i ≠ j := by intro h; rw [h] at hir; exact hjr hir
    rw [hji, hii, diagJoin_apply_castAdd_natAdd, ite_eq_right hij, Int.cast_zero]
  · have hii : (⟨2 * i.val + a.val, hi⟩ : Fin (2 * r + 2 * s)) =
        Fin.natAdd (2 * r) ⟨2 * (i.val - r) + a.val, by omega⟩ := Fin.ext (by dsimp; omega)
    have hji : (⟨2 * j.val + b.val, hj⟩ : Fin (2 * r + 2 * s)) =
        Fin.castAdd (2 * s) ⟨2 * j.val + b.val, by omega⟩ := rfl
    have hij : i ≠ j := by intro h; rw [← h] at hjr; exact hir hjr
    rw [hji, hii, diagJoin_apply_natAdd_castAdd, ite_eq_right hij, Int.cast_zero]
  · have hii : (⟨2 * i.val + a.val, hi⟩ : Fin (2 * r + 2 * s)) =
        Fin.natAdd (2 * r) (block2Idx ⟨i.val - r, by omega⟩ a) := Fin.ext (by dsimp; omega)
    have hji : (⟨2 * j.val + b.val, hj⟩ : Fin (2 * r + 2 * s)) =
        Fin.natAdd (2 * r) (block2Idx ⟨j.val - r, by omega⟩ b) := Fin.ext (by dsimp; omega)
    rw [hji, hii, diagJoin_apply_natAdd_natAdd]
    by_cases hij : i = j
    · subst hij
      rw [repeatBlock2_block2Idx_same, ite_eq_left rfl, block010Int_apply]
      fin_cases a <;> fin_cases b <;> decide
    · have hne : (⟨i.val - r, by omega⟩ : Fin s) ≠ ⟨j.val - r, by omega⟩ := fun h ↦ by
        have hv : i.val - r = j.val - r := congr_arg Fin.val h
        exact hij (Fin.ext (by omega))
      rw [repeatBlock2_block2Idx_of_ne _ hne, ite_eq_right hij, Int.cast_zero]

/-- Standard symplectic-radical basis `(e, f, h)` of `mod2Bilin (mod4NormalFormInt r s t p m)` on
`Fin (2 * r + 2 * s + 2 * t + p + m) → ZMod 2`. -/
theorem isSymplecticRadicalBasis_mod4NormalFormInt (r s t p m : ℕ) :
    LinearMap.BilinForm.IsSymplecticRadicalBasis
      (mod2Bilin (mod4NormalFormInt r s t p m))
      (fun i : Fin (r + s) ↦ Pi.single ⟨2 * i.val, by omega⟩ 1)
      (fun i : Fin (r + s) ↦ Pi.single ⟨2 * i.val + 1, by omega⟩ 1)
      (fun l : Fin (2 * t + p + m) ↦ Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ 1) := by
  let b := (Pi.basisFun (ZMod 2) (Fin (2 * r + 2 * s + 2 * t + p + m))).reindex
    (normalFormCoordEquiv r s t p m).symm
  have hfam : LinearMap.BilinForm.symplecticRadicalFamily
      (fun i : Fin (r + s) ↦ Pi.single ⟨2 * i.val, by omega⟩ (1 : ZMod 2))
      (fun i : Fin (r + s) ↦ Pi.single ⟨2 * i.val + 1, by omega⟩ (1 : ZMod 2))
      (fun l : Fin (2 * t + p + m) ↦
        Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ (1 : ZMod 2)) = ⇑b := by
    ext u; rcases u with (i | i) | l <;> simp [b, normalFormCoordEquiv]
  rw [LinearMap.BilinForm.isSymplecticRadicalBasis_iff, hfam]
  refine ⟨b.linearIndependent, b.span_eq, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa using mod2Bilin_mod4NormalFormInt_pair r s t p m i j 0 1
  · intro i j
    simpa using mod2Bilin_mod4NormalFormInt_pair r s t p m i j 0 0
  · intro i j
    simpa using mod2Bilin_mod4NormalFormInt_pair r s t p m i j 1 1
  · intro l
    rw [← subspaceV0Bar_eq_ker_mod2Bilin _,
      mem_subspaceV0Bar_mod4NormalFormInt]
    intro i hi
    have hne : i ≠ ⟨2 * r + 2 * s + l.val, by omega⟩ := fun h ↦ by
      have hv := congr_arg Fin.val h; dsimp at hv; omega
    simp [hne]

private theorem assocQuadForm_mod4NormalFormInt_single_pair (r s t p m : ℕ)
    (i : Fin (r + s)) (a : Fin 2) :
    assocQuadForm (mod4NormalFormInt r s t p m) (isEvenDiagSymm_mod4NormalFormInt r s t p m)
      (Pi.single ⟨2 * i.val + a.val, by omega⟩ 1) = if i.val < r then 1 else 0 := by
  rw [assocQuadForm_single_one]
  have hi : 2 * i.val + a.val < 2 * r + 2 * s := by omega
  have hcast : mod4NormalFormInt r s t p m ⟨2 * i.val + a.val, by omega⟩
      ⟨2 * i.val + a.val, by omega⟩ =
      diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int)
        ⟨2 * i.val + a.val, hi⟩ ⟨2 * i.val + a.val, hi⟩ := by
    rw [mod4NormalFormInt_def]
    have hidx : ∀ hk : 2 * i.val + a.val < 2 * r + 2 * s + 2 * t + p + m,
        (⟨2 * i.val + a.val, hk⟩ : Fin (2 * r + 2 * s + 2 * t + p + m)) =
          Fin.castAdd m (Fin.castAdd p (Fin.castAdd (2 * t) ⟨2 * i.val + a.val, hi⟩)) :=
      fun _ ↦ rfl
    rw [hidx]
    simp only [diagJoin_apply_castAdd_castAdd]
  rw [hcast]
  by_cases hir : i.val < r
  · have hii : (⟨2 * i.val + a.val, hi⟩ : Fin (2 * r + 2 * s)) =
        Fin.castAdd (2 * s) (block2Idx ⟨i.val, hir⟩ a) := rfl
    rw [ite_eq_left hir, hii, diagJoin_apply_castAdd_castAdd, repeatBlock2_block2Idx_same,
      block212Int_apply, ite_eq_left rfl]
    decide
  · have hii : (⟨2 * i.val + a.val, hi⟩ : Fin (2 * r + 2 * s)) =
        Fin.natAdd (2 * r) (block2Idx ⟨i.val - r, by omega⟩ a) := Fin.ext (by dsimp; omega)
    rw [ite_eq_right hir, hii, diagJoin_apply_natAdd_natAdd, repeatBlock2_block2Idx_same,
      block010Int_apply, ite_eq_left rfl]
    decide

/-- Modulo-`2` parity identity `(p : ZMod 2) = finrank (subspaceV0Bar A / subspaceV000Bar A)` for
any matrix admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem natCast_p_eq_finrank_quotient_of_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    (p : ZMod 2) =
      (Module.finrank (ZMod 2)
        (subspaceV0Bar A ⧸ (subspaceV000Bar A).comap (subspaceV0Bar A).subtype) : ZMod 2) := by
  rw [finrank_quotient_subspaceV0Bar_subspaceV000Bar_eq hNF, Nat.cast_add, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- Modulo-`2` parity identity `(p : ZMod 2) = finrank (subspaceV0Bar A / subspaceV000Bar A)` when
`IsNormalFormMod4 A r s t p m`. -/
theorem natCast_p_eq_finrank_quotient_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) :
    (p : ZMod 2) =
      (Module.finrank (ZMod 2)
        (subspaceV0Bar A ⧸ (subspaceV000Bar A).comap (subspaceV0Bar A).subtype) : ZMod 2) :=
  natCast_p_eq_finrank_quotient_of_hasNormalFormMod4 hNF.hasNormalFormMod4

/-- When `assocQuadForm A hA` vanishes on `subspaceV0Bar A` and `HasNormalFormMod4 A r s t p m`,
the `ZMod 2` Arf invariant `(assocQuadForm A hA).zmod2Arf` equals `(r : ZMod 2)`. -/
theorem natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m)
    (hker : ∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) :
    (r : ZMod 2) = (assocQuadForm A hA).zmod2Arf := by
  have hp : p = 0 := (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mp hker
  obtain ⟨hn, hcong⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF
  subst hn
  have hA₀ := isEvenDiagSymm_mod4NormalFormInt r s t p m
  have hcong' : IsMod4Congruent A (mod4NormalFormInt r s t p m) := by simpa using hcong
  obtain ⟨φ⟩ := hcong'.symm.equivalent_assocQuadForm hA₀ hA
  rw [(QuadraticForm.zmod2Arf_eq_of_isometryEquiv φ).symm]
  have hker₀ : ∀ x ∈ LinearMap.ker (assocQuadForm _ hA₀).polarBilin,
      assocQuadForm (mod4NormalFormInt r s t p m) hA₀ x = 0 := by
    rw [polarBilin_assocQuadForm, ← subspaceV0Bar_eq_ker_mod2Bilin _]
    exact (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA₀
      (isNormalFormMod4_mod4NormalFormInt r s t p m).hasNormalFormMod4).mpr hp
  have hb₀ : LinearMap.BilinForm.IsSymplecticRadicalBasis
      (assocQuadForm (mod4NormalFormInt r s t p m) hA₀).polarBilin
      (fun i : Fin (r + s) ↦ Pi.single ⟨2 * i.val, by omega⟩ 1)
      (fun i : Fin (r + s) ↦ Pi.single ⟨2 * i.val + 1, by omega⟩ 1)
      (fun l : Fin (2 * t + p + m) ↦ Pi.single ⟨2 * r + 2 * s + l.val, by omega⟩ 1) := by
    rw [polarBilin_assocQuadForm]
    exact isSymplecticRadicalBasis_mod4NormalFormInt r s t p m
  rw [QuadraticForm.zmod2Arf_eq_sum_of_isSymplecticRadicalBasis hb₀ hker₀]
  have hterm : ∀ i : Fin (r + s),
      assocQuadForm (mod4NormalFormInt r s t p m) hA₀ (Pi.single ⟨2 * i.val, by omega⟩ 1) *
        assocQuadForm (mod4NormalFormInt r s t p m) hA₀
          (Pi.single ⟨2 * i.val + 1, by omega⟩ 1) =
        if i.val < r then 1 else 0 := fun i ↦ by
    have h0 := assocQuadForm_mod4NormalFormInt_single_pair r s t p m i 0
    have h1 := assocQuadForm_mod4NormalFormInt_single_pair r s t p m i 1
    simp only [Fin.val_zero, add_zero, Fin.val_one] at h0 h1
    rw [h0, h1]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter fun i : Fin (r + s) ↦ i.val < r).card = r := by
    let f : Fin r ↪ {i : Fin (r + s) // i ∈ Finset.univ.filter fun i : Fin (r + s) ↦ i.val < r} :=
      ⟨fun i ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩,
        fun i j h ↦ Fin.ext (by simpa [Subtype.ext_iff, Fin.ext_iff] using h)⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨⟨v, _⟩, hmem⟩
      have hlt : v < r := (Finset.mem_filter.mp hmem).2
      exact ⟨⟨v, hlt⟩, rfl⟩
    have hbij := Equiv.ofBijective f ⟨f.injective, hsurj⟩
    rw [← Fintype.card_coe, ← Fintype.card_congr hbij, Fintype.card_fin]
  simp [hcard]

/-- When `assocQuadForm A hA` vanishes on `subspaceV0Bar A` and `IsNormalFormMod4 A r s t p m`,
the `ZMod 2` Arf invariant `(assocQuadForm A hA).zmod2Arf` equals `(r : ZMod 2)`. -/
theorem natCast_r_eq_zmod2Arf_of_isNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m)
    (hker : ∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) :
    (r : ZMod 2) = (assocQuadForm A hA).zmod2Arf :=
  natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 hA hNF.hasNormalFormMod4 hker

/-- Combined linear-algebraic and Arf parameter identities for any even-diagonal symmetric matrix
`A` admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem hasNormalFormMod4_param_invariants {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : HasNormalFormMod4 A r s t p m) :
    m = Module.finrank (ZMod 2) (subspaceV000Bar A) ∧
      2 * t + p + m = Module.finrank (ZMod 2) (subspaceV0Bar A) ∧
      (p : ZMod 2) =
        (Module.finrank (ZMod 2)
          (subspaceV0Bar A ⧸ (subspaceV000Bar A).comap (subspaceV0Bar A).subtype) : ZMod 2) ∧
      ((∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) →
        (r : ZMod 2) = (assocQuadForm A hA).zmod2Arf) :=
  ⟨(finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF).symm,
    (finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF).symm,
    natCast_p_eq_finrank_quotient_of_hasNormalFormMod4 hNF,
    natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 hA hNF⟩

/-- Combined linear-algebraic and Arf parameter identities when `IsNormalFormMod4 A r s t p m`. -/
theorem normalFormMod4_param_invariants {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) {r s t p m : ℕ} (hNF : IsNormalFormMod4 A r s t p m) :
    m = Module.finrank (ZMod 2) (subspaceV000Bar A) ∧
      2 * t + p + m = Module.finrank (ZMod 2) (subspaceV0Bar A) ∧
      (p : ZMod 2) =
        (Module.finrank (ZMod 2)
          (subspaceV0Bar A ⧸ (subspaceV000Bar A).comap (subspaceV0Bar A).subtype) : ZMod 2) ∧
      ((∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) →
        (r : ZMod 2) = (assocQuadForm A hA).zmod2Arf) :=
  hasNormalFormMod4_param_invariants hA hNF.hasNormalFormMod4

end ParameterInvariants

/-! ### 6. Modulo-4 Congruence Classification of Normal Forms -/

section NormalFormClassification

/-- Two even-diagonal symmetric `n × n` integer matrices `A` and `A'` admitting modulo-`4` normal
forms `(r, s, t, p, m)` and `(r', s', t', p', m')` are unimodularly congruent modulo `4` if and
only if `m = m'` and their associated quadratic forms `assocQuadForm A hA` and
`assocQuadForm A' hA'` are equivalent over `ZMod 2`. -/
theorem isMod4Congruent_iff_of_hasNormalFormMod4 {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') {r s t p m r' s' t' p' m' : ℕ}
    (hNF : HasNormalFormMod4 A r s t p m) (hNF' : HasNormalFormMod4 A' r' s' t' p' m') :
    IsMod4Congruent A A' ↔
      m = m' ∧ (assocQuadForm A hA).Equivalent (assocQuadForm A' hA') := by
  constructor
  · intro hcong
    refine ⟨?_, hcong.equivalent_assocQuadForm hA hA'⟩
    have hm := hcong.finrank_subspaceV000Bar_eq
    rwa [finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF,
      finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF'] at hm
  · rintro ⟨rfl, heq⟩
    rw [QuadraticForm.equivalent_zmod2_iff,
      polarBilin_assocQuadForm A hA, polarBilin_assocQuadForm A' hA',
      ← subspaceV0Bar_eq_ker_mod2Bilin A,
      ← subspaceV0Bar_eq_ker_mod2Bilin A'] at heq
    obtain ⟨hdim0, himg, harf⟩ := heq
    rw [finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF,
      finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF'] at hdim0
    have hsz := hNF.size_eq
    have hsz' := hNF'.size_eq
    have hrs : r + s = r' + s' := by omega
    by_cases hp : p = 0
    · have hker0 : ∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0 :=
        (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mpr hp
      have himg0 : assocQuadForm A hA '' (subspaceV0Bar A : Set (Fin n → ZMod 2)) = {0} :=
        (assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff hA hNF).mpr hp
      have hp' : p' = 0 :=
        (assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff hA' hNF').mp
          (himg.symm.trans himg0)
      have hker0' : ∀ u ∈ subspaceV0Bar A', assocQuadForm A' hA' u = 0 :=
        (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA' hNF').mpr hp'
      have ht_eq : t = t' := by omega
      subst hp; subst hp'; subst ht_eq
      have hr_cast : (r : ZMod 2) = (r' : ZMod 2) := by
        rw [natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 hA hNF hker0,
          natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 hA' hNF' hker0', harf hker0]
      have hr_mod : r % 2 = r' % 2 := (ZMod.natCast_eq_natCast_iff' r r' 2).mp hr_cast
      obtain ⟨r₁, s₁, hr₁, hrmod₁, hrs₁, hNF₁⟩ := exists_hasNormalFormMod4_r_le_one hNF
      obtain ⟨r₁', s₁', hr₁', hrmod₁', hrs₁', hNF₁'⟩ := exists_hasNormalFormMod4_r_le_one hNF'
      have hr₁_eq : r₁ = r₁' := by omega
      have hs₁_eq : s₁ = s₁' := by omega
      subst hr₁_eq; subst hs₁_eq
      obtain ⟨_, hc₁⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF₁
      obtain ⟨_, hc₁'⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF₁'
      exact hc₁.trans hc₁'.symm
    · have hp1 : 1 ≤ p := by omega
      have himgU : assocQuadForm A hA '' (subspaceV0Bar A : Set (Fin n → ZMod 2)) = Set.univ :=
        (assocQuadForm_image_subspaceV0Bar_eq_univ_iff hA hNF).mpr hp1
      have hp1' : 1 ≤ p' :=
        (assocQuadForm_image_subspaceV0Bar_eq_univ_iff hA' hNF').mp (himg.symm.trans himgU)
      obtain ⟨t₁, p₁, hp₁_le, hp₁_mod, hp₁_zero, hNF₁⟩ := exists_hasNormalFormMod4_p_le_two hNF
      obtain ⟨t₁', p₁', hp₁'_le, hp₁'_mod, hp₁'_zero, hNF₁'⟩ :=
        exists_hasNormalFormMod4_p_le_two hNF'
      have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ hp (hp₁_zero.mpr h0)
      have hp₁'_ne : p₁' ≠ 0 := by intro h0; have := hp₁'_zero.mpr h0; omega
      have hp_mod : p % 2 = p' % 2 := by omega
      have hp₁_eq : p₁ = p₁' := by omega
      subst hp₁_eq
      have hsz₁ := hNF₁.size_eq
      have hsz₁' := hNF₁'.size_eq
      have ht₁_eq : t₁ = t₁' := by omega
      subst ht₁_eq
      have hNF₂ := hasNormalFormMod4_zero_r_of_one_le_p hNF₁ (by omega)
      have hNF₂' := hasNormalFormMod4_zero_r_of_one_le_p hNF₁' (by omega)
      rw [← hrs] at hNF₂'
      obtain ⟨_, hc₂⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF₂
      obtain ⟨_, hc₂'⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp hNF₂'
      exact hc₂.trans hc₂'.symm

/-- Two even-diagonal symmetric `n × n` integer matrices `A` and `A'` in modulo-`4` normal forms
`(r, s, t, p, m)` and `(r', s', t', p', m')` are unimodularly congruent modulo `4` if and only if
`m = m'` and their associated quadratic forms `assocQuadForm A hA` and `assocQuadForm A' hA'` are
equivalent over `ZMod 2`. -/
theorem isMod4Congruent_iff_of_isNormalFormMod4 {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') {r s t p m r' s' t' p' m' : ℕ}
    (hNF : IsNormalFormMod4 A r s t p m) (hNF' : IsNormalFormMod4 A' r' s' t' p' m') :
    IsMod4Congruent A A' ↔
      m = m' ∧ (assocQuadForm A hA).Equivalent (assocQuadForm A' hA') :=
  isMod4Congruent_iff_of_hasNormalFormMod4 hA hA' hNF.hasNormalFormMod4 hNF'.hasNormalFormMod4

end NormalFormClassification

end Papers.arxiv_2403_10626
