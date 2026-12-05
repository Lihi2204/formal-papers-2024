module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.RelIso.Basic

/-!
# Schubert Normal Form and Canonical Subspace Isomorphisms

Formalizes Section 3 of `arXiv:2407.17796v1` on matrices in Schubert normal form (column-reduced
echelon form), the unique Schubert normal form matrix $M(X)$ representing a $k$-dimensional
subspace $X \subseteq \mathbb{F}_q^n$, the canonical linear isomorphism
$\tau(X) : \mathbb{F}_q^k \xrightarrow{\sim} X$, the induced subspace lattice order isomorphism,
and the induced $\mathbb{C}$-linear isomorphism
$\mu(X) : \mathbb{C}[B_q(k)] \xrightarrow{\sim} \mathbb{C}[B_q(X)]$ intertwining the up, down,
projection, adjacency, and dual adjacency operators.

## Main declarations

- `IsSchubertNormalForm`: predicate characterizing $n \times k$ matrices in Schubert normal form.
- `existsUnique_schubertNormalForm`, `schubertMatrix`: existence and uniqueness of the Schubert
  normal form matrix $M(X)$ with column space $X$.
- `schubertEquiv`, `schubertSubmoduleMap`, `finrank_schubertSubmoduleMap`: canonical linear
  isomorphism $(F^k) \simeqₗ[F] X$ and dimension-preserving lattice order isomorphism
  $B_q(k) \simeq_o B_q(X)$.
- `stdVecSub`, `projOpSub`, `upLevelOpSub`, `upOpSub`, `downLevelOpSub`, `downOpSub`, `adjOpSub`,
  `dualAdjOpSub`: standard basis and operators on $\mathbb{C}[B_q(X)]$.
- `schubertVecEquiv` and intertwining theorems (`schubertVecEquiv_upOp`,
  `schubertVecEquiv_downLevelOp`, `schubertVecEquiv_downOp`, `schubertVecEquiv_projOp`,
  `schubertVecEquiv_adjOp`, `schubertVecEquiv_dualAdjOp`).

## Source correspondence

- Source: `main.tex` (`arXiv:2407.17796v1`), Section 3 (Schubert
  normal form, $M(X)$, $\tau(X)$, and $\mu(X)$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Matrix Papers.arxiv_2407_17796

section SchubertNormalForm

/-- An $n \times k$ matrix $M$ over a field $F$ is in *Schubert normal form* (column-reduced
echelon form) if there exists a strictly monotone pivot-row function $r : \mathrm{Fin}\,k \to
\mathrm{Fin}\,n$ such that the submatrix on rows $r_0, \dots, r_{k-1}$ is $I_k$ and all entries
below row $r_j$ in column $j$ vanish. -/
def IsSchubertNormalForm {F : Type*} [Field F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F) : Prop :=
  ∃ r : Fin k → Fin n, StrictMono r ∧
    (∀ j : Fin k, M (r j) j = 1) ∧
    (∀ j j' : Fin k, j ≠ j' → M (r j) j' = 0) ∧
    (∀ (i : Fin n) (j : Fin k), r j < i → M i j = 0)

private lemma mulVec_pivot_eq {F : Type*} [Field F] {n k : ℕ}
    {M : Matrix (Fin n) (Fin k) F} {r : Fin k → Fin n}
    (hr1 : ∀ j : Fin k, M (r j) j = 1) (hr0 : ∀ j j' : Fin k, j ≠ j' → M (r j) j' = 0)
    (v : Fin k → F) (j : Fin k) :
    (M *ᵥ v) (r j) = v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · rw [hr1, one_mul]
  · intro j' _ hj'
    rw [hr0 j j' hj'.symm, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

lemma isSchubertNormalForm_injective {F : Type*} [Field F] {n k : ℕ}
    {M : Matrix (Fin n) (Fin k) F} (hM : IsSchubertNormalForm M) :
    Function.Injective M.mulVecLin := by
  obtain ⟨r, _, hr1, hr0, _⟩ := hM
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  ext j
  have h0 : (M *ᵥ v) (r j) = 0 := congrFun hv (r j)
  rwa [mulVec_pivot_eq hr1 hr0] at h0

private lemma strictMono_fin_eq_id {k : ℕ} {σ : Fin k → Fin k} (hσ : StrictMono σ) :
    ∀ j : Fin k, σ j = j := by
  have hbij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ.injective, rfl⟩
  let e : Fin k ≃ Fin k := Equiv.ofBijective σ hbij
  have hsum : ∑ j : Fin k, (σ j : ℕ) = ∑ j : Fin k, (j : ℕ) :=
    Equiv.sum_comp e (fun j : Fin k ↦ (j : ℕ))
  intro j
  by_contra hne
  have hle : ∀ x : Fin k, (x : ℕ) ≤ (σ x : ℕ) := fun x ↦ hσ.id_le x
  have hlt : (j : ℕ) < (σ j : ℕ) := lt_of_le_of_ne (hle j) (Ne.symm (Fin.val_ne_of_ne hne))
  have hstrict : ∑ x : Fin k, (x : ℕ) < ∑ x : Fin k, (σ x : ℕ) :=
    Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨j, Finset.mem_univ j, hlt⟩
  omega

private lemma unique_schubertNormalForm {F : Type*} [Field F] {n k : ℕ}
    {M M' : Matrix (Fin n) (Fin k) F}
    (hM : IsSchubertNormalForm M) (hM' : IsSchubertNormalForm M')
    (hrange : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin) :
    M = M' := by
  classical
  obtain ⟨r, hr_mono, hr1, hr0, hr_below⟩ := hM
  obtain ⟨r', hr'_mono, hr'1, hr'0, hr'_below⟩ := hM'
  let C : Matrix (Fin k) (Fin k) F := fun j j' ↦ M' (r j) j'
  have hMC : ∀ (i : Fin n) (j' : Fin k), M' i j' = ∑ j : Fin k, M i j * C j j' := by
    intro i j'
    have hmem : M'.mulVecLin (Pi.single j' 1) ∈ LinearMap.range M.mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single j' 1, rfl⟩
    obtain ⟨c, hc⟩ := hmem
    have hcol : ∀ row : Fin n, (M *ᵥ c) row = M' row j' := fun row ↦ by
      have hrow := congrFun hc row
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hrow
    have hcj : ∀ j : Fin k, c j = C j j' := fun j ↦ by
      rw [← mulVec_pivot_eq hr1 hr0 c j, hcol (r j)]
    rw [← hcol i, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcj j]
  have hex_pivot : ∀ j' : Fin k, ∃ j : Fin k, r j = r' j' := by
    intro j'
    have h1 : ∑ j : Fin k, M (r' j') j * C j j' = 1 := by
      rw [← hMC (r' j') j', hr'1 j']
    have hex0 : ∃ j₀ : Fin k, M (r' j') j₀ * C j₀ j' ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at h1
    obtain ⟨j₀, hj₀⟩ := hex0
    let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ C j j' ≠ 0)
    have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, right_ne_zero_of_mul hj₀⟩
    have hS : S.Nonempty := ⟨j₀, hj₀_mem⟩
    let j_max := S.max' hS
    have hC_max : C j_max j' ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hM'_max : M' (r j_max) j' ≠ 0 := by
      rw [hMC (r j_max) j', Finset.sum_eq_single j_max]
      · rw [hr1 j_max, one_mul]; exact hC_max
      · intro j _ hj; rw [hr0 j_max j hj.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ j_max) hm
    have hle1 : r j_max ≤ r' j' := not_lt.mp fun hlt ↦ hM'_max (hr'_below (r j_max) j' hlt)
    have hle2 : r' j' ≤ r j₀ :=
      not_lt.mp fun hlt ↦ left_ne_zero_of_mul hj₀ (hr_below (r' j') j₀ hlt)
    have hle3 : r j₀ ≤ r j_max := hr_mono.monotone (Finset.le_max' S j₀ hj₀_mem)
    exact ⟨j_max, le_antisymm hle1 (le_trans hle2 hle3)⟩
  let σ : Fin k → Fin k := fun j' ↦ Classical.choose (hex_pivot j')
  have hσ_spec : ∀ j' : Fin k, r (σ j') = r' j' := fun j' ↦ Classical.choose_spec (hex_pivot j')
  have hσ_mono : StrictMono σ := fun a b hab ↦
    hr_mono.lt_iff_lt.mp (by rw [hσ_spec a, hσ_spec b]; exact hr'_mono hab)
  have hr_eq : r = r' := funext fun j' ↦ by
    rw [← hσ_spec j', strictMono_fin_eq_id hσ_mono j']
  ext i j'
  rw [hMC i j', Finset.sum_eq_single j']
  · have hdiag : C j' j' = 1 := by
      dsimp [C]
      rw [hr_eq, hr'1 j']
    rw [hdiag, mul_one]
  · intro j _ hj
    have hoff : C j j' = 0 := by
      dsimp [C]
      rw [hr_eq]
      exact hr'0 j j' hj
    rw [hoff, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ j') hm

private lemma exists_schubertNormalForm {F : Type*} [Field F] {n : ℕ} :
    ∀ {k : ℕ} (X : Submodule F (Fin n → F)), Module.finrank F X = k →
      ∃ M : Matrix (Fin n) (Fin k) F, IsSchubertNormalForm M ∧ LinearMap.range M.mulVecLin = X
  | 0, X, hk => by
    have hX : X = ⊥ := Submodule.finrank_eq_zero.mp hk
    refine ⟨Matrix.of fun _ j ↦ Fin.elim0 j, ⟨Fin.elim0, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩, ?_⟩
    subst hX
    ext v
    simp [eq_comm]
  | k + 1, X, hk => by
    classical
    have hX_ne : X ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hk
      omega
    obtain ⟨v_ne, hv_neX, hv_ne0⟩ := Submodule.ne_bot_iff X |>.mp hX_ne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne0
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ∃ v ∈ X, v i ≠ 0)
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, v_ne, hv_neX, hi₀⟩⟩
    let r_last : Fin n := S.max' hS_ne
    obtain ⟨v₀, hv₀X, hv₀_last⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have h_above : ∀ (i : Fin n) (v : Fin n → F), v ∈ X → r_last < i → v i = 0 := by
      intro i v hv hlt
      by_contra hvi
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, v, hv, hvi⟩
      exact not_le_of_gt hlt (Finset.le_max' S i hmem)
    let u₀ : Fin n → F := (v₀ r_last)⁻¹ • v₀
    have hu₀X : u₀ ∈ X := X.smul_mem _ hv₀X
    have hu₀_last : u₀ r_last = 1 := by
      dsimp only [u₀, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hv₀_last
    let evalLast : X →ₗ[F] F :=
      { toFun := fun x ↦ (x : Fin n → F) r_last
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let X' : Submodule F (Fin n → F) := (LinearMap.ker evalLast).map X.subtype
    have hmem_X' : ∀ w : Fin n → F, w ∈ X' ↔ w ∈ X ∧ w r_last = 0 := by
      intro w
      constructor
      · rintro ⟨⟨x, hxX⟩, hker, rfl⟩
        exact ⟨hxX, hker⟩
      · rintro ⟨hwX, hw0⟩
        exact ⟨⟨w, hwX⟩, hw0, rfl⟩
    have hrange_top : LinearMap.range evalLast = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨c • ⟨u₀, hu₀X⟩, ?_⟩
      simp [evalLast, hu₀_last]
    have hfin_X' : Module.finrank F X' = k := by
      have hinj : Function.Injective X.subtype := Submodule.injective_subtype X
      have hmap : Module.finrank F X' = Module.finrank F (LinearMap.ker evalLast) :=
        ((LinearMap.ker evalLast).equivMapOfInjective X.subtype hinj).finrank_eq.symm
      rw [hmap]
      have hrn := LinearMap.finrank_range_add_finrank_ker evalLast
      rw [hrange_top, finrank_top, Module.finrank_self, hk] at hrn
      omega
    obtain ⟨M', ⟨r', hr'_mono, hr'1, hr'0, hr'_below⟩, hrange'⟩ :=
      exists_schubertNormalForm X' hfin_X'
    have hcol_X' : ∀ j : Fin k, (fun i : Fin n ↦ M' i j) ∈ X' := by
      intro j
      rw [← hrange']
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hr'_lt : ∀ j : Fin k, r' j < r_last := by
      intro j
      obtain ⟨hcolX, hcol_last⟩ := (hmem_X' (fun i ↦ M' i j)).mp (hcol_X' j)
      have hne1 : M' (r' j) j ≠ 0 := by rw [hr'1 j]; exact one_ne_zero
      have hne_last : r' j ≠ r_last := fun h ↦ hne1 (h ▸ hcol_last)
      have hle_last : r' j ≤ r_last := not_lt.mp fun hlt ↦ hne1 (h_above (r' j) _ hcolX hlt)
      exact lt_of_le_of_ne hle_last hne_last
    let u : Fin n → F := u₀ - ∑ a : Fin k, u₀ (r' a) • (fun i ↦ M' i a)
    have huX : u ∈ X :=
      X.sub_mem hu₀X (X.sum_mem fun a _ ↦ X.smul_mem _ ((hmem_X' _).mp (hcol_X' a)).1)
    have hu_last : u r_last = 1 := by
      simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum0 : ∑ a : Fin k, u₀ (r' a) * M' r_last a = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [((hmem_X' _).mp (hcol_X' a)).2, mul_zero]
      rw [hu₀_last, hsum0, sub_zero]
    have hu_above : ∀ i : Fin n, r_last < i → u i = 0 := fun i hlt ↦ h_above i u huX hlt
    have hu_pivot : ∀ b : Fin k, u (r' b) = 0 := by
      intro b
      simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · rw [hr'1 b, mul_one, sub_self]
      · intro a _ hab
        rw [hr'0 b a hab.symm, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ b) hm
    let r : Fin (k + 1) → Fin n := Fin.lastCases r_last r'
    let M : Matrix (Fin n) (Fin (k + 1)) F := fun i ↦ Fin.lastCases (u i) (fun j ↦ M' i j)
    refine ⟨M, ⟨r, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a b
      revert a b
      refine Fin.lastCases (Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
        (fun jb h ↦ absurd (lt_trans h (Fin.castSucc_lt_last jb)) (lt_irrefl _))) fun ja ↦
        Fin.lastCases (fun _ ↦ by simpa [r] using hr'_lt ja)
          (fun jb h ↦ by simpa [r] using hr'_mono (Fin.castSucc_lt_castSucc_iff.mp h))
    · intro j
      revert j
      refine Fin.lastCases (by simp [M, r, hu_last]) (fun j' ↦ by simp [M, r, hr'1 j'])
    · intro j j'
      revert j j'
      refine Fin.lastCases
        (Fin.lastCases (fun h ↦ absurd rfl h)
          (fun jb _ ↦ by simpa [M, r] using ((hmem_X' _).mp (hcol_X' jb)).2))
        fun ja ↦ Fin.lastCases (fun _ ↦ by simpa [M, r] using hu_pivot ja)
          (fun jb h ↦ by simpa [M, r] using hr'0 ja jb (fun h' ↦ h (congrArg Fin.castSucc h')))
    · intro i j
      revert j
      refine Fin.lastCases (fun h ↦ by simpa [M, r] using hu_above i (by simpa [r] using h))
        (fun ja h ↦ by simpa [M, r] using hr'_below i ja (by simpa [r] using h))
    · ext w
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨v, rfl⟩
        have hvec : M *ᵥ v =
            v (Fin.last k) • u + ∑ j : Fin k, v j.castSucc • (fun i ↦ M' i j) := by
          ext i
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm, add_comm]
        rw [hvec]
        exact X.add_mem (X.smul_mem _ huX)
          (X.sum_mem fun j _ ↦ X.smul_mem _ ((hmem_X' _).mp (hcol_X' j)).1)
      · intro hwX
        let w' : Fin n → F := w - w r_last • u
        have hw'X' : w' ∈ X' := (hmem_X' w').mpr
          ⟨X.sub_mem hwX (X.smul_mem _ huX), by simp [w', hu_last]⟩
        rw [← hrange'] at hw'X'
        obtain ⟨v', hv'⟩ := hw'X'
        refine ⟨Fin.lastCases (w r_last) v', ?_⟩
        ext i
        have hv'i : (M' *ᵥ v') i = w' i := congrFun hv' i
        simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
          Fin.lastCases_last] at hv'i ⊢
        simp [hv'i, mul_comm, w']

/-- For every $k$-dimensional subspace $X \subseteq F^n$, there exists a unique $n \times k$
matrix $M$ in Schubert normal form whose column space is $X$. -/
theorem existsUnique_schubertNormalForm {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    ∃! M : Matrix (Fin n) (Fin k) F, IsSchubertNormalForm M ∧ LinearMap.range M.mulVecLin = X := by
  obtain ⟨M, hM, hrange⟩ := exists_schubertNormalForm X hk
  exact ⟨M, ⟨hM, hrange⟩, fun M' ⟨hM', hrange'⟩ ↦
    unique_schubertNormalForm hM' hM (hrange'.trans hrange.symm)⟩

/-- The unique $n \times k$ matrix $M(X)$ in Schubert normal form whose column space is $X$. -/
noncomputable def schubertMatrix {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    Matrix (Fin n) (Fin k) F :=
  Classical.choose (existsUnique_schubertNormalForm X hk)

lemma isSchubertNormalForm_schubertMatrix {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    IsSchubertNormalForm (schubertMatrix X hk) :=
  (Classical.choose_spec (existsUnique_schubertNormalForm X hk)).1.1

lemma range_schubertMatrix {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    LinearMap.range (schubertMatrix X hk).mulVecLin = X :=
  (Classical.choose_spec (existsUnique_schubertNormalForm X hk)).1.2

lemma eq_schubertMatrix {F : Type*} [Field F] {n k : ℕ}
    {X : Submodule F (Fin n → F)} (hk : Module.finrank F X = k)
    {M : Matrix (Fin n) (Fin k) F}
    (hM : IsSchubertNormalForm M) (hrange : LinearMap.range M.mulVecLin = X) :
    M = schubertMatrix X hk :=
  (Classical.choose_spec (existsUnique_schubertNormalForm X hk)).2 M ⟨hM, hrange⟩

end SchubertNormalForm

section CanonicalIsomorphisms

/-- The canonical $F$-linear isomorphism $\tau(X) : F^k \xrightarrow{\sim} X$ sending the $j$-th
standard basis vector $e_j$ to the $j$-th column of the Schubert normal form matrix $M(X)$. -/
noncomputable def schubertEquiv {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    (Fin k → F) ≃ₗ[F] X :=
  LinearEquiv.ofBijective
    ((schubertMatrix X hk).mulVecLin.codRestrict X fun v ↦ by
      have hmem : (schubertMatrix X hk).mulVecLin v ∈
          LinearMap.range (schubertMatrix X hk).mulVecLin := ⟨v, rfl⟩
      rwa [range_schubertMatrix X hk] at hmem)
    ⟨fun v₁ v₂ h ↦
      isSchubertNormalForm_injective (isSchubertNormalForm_schubertMatrix X hk)
        (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
       rw [← range_schubertMatrix X hk] at hx
       obtain ⟨v, hv⟩ := hx
       exact ⟨v, Subtype.ext hv⟩⟩

@[simp, grind =] lemma coe_schubertEquiv_apply {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) (v : Fin k → F) :
    (schubertEquiv X hk v : Fin n → F) = (schubertMatrix X hk) *ᵥ v := rfl

lemma coe_schubertEquiv_single {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) (j : Fin k) :
    (schubertEquiv X hk (Pi.single j 1) : Fin n → F) = fun i ↦ schubertMatrix X hk i j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The order isomorphism between the subspace lattices $B_q(k)$ and $B_q(X)$ induced by
$\tau(X) : F^k \xrightarrow{\sim} X$. -/
noncomputable def schubertSubmoduleMap {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    Submodule F (Fin k → F) ≃o Submodule F X :=
  Submodule.orderIsoMapComap (schubertEquiv X hk)

lemma schubertSubmoduleMap_apply {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (Y : Submodule F (Fin k → F)) :
    schubertSubmoduleMap X hk Y = Y.map (schubertEquiv X hk).toLinearMap := rfl

lemma finrank_schubertSubmoduleMap {F : Type*} [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (Y : Submodule F (Fin k → F)) :
    Module.finrank F (schubertSubmoduleMap X hk Y) = Module.finrank F Y :=
  (Y.equivMapOfInjective (schubertEquiv X hk).toLinearMap
    (schubertEquiv X hk).injective).finrank_eq.symm

end CanonicalIsomorphisms

section LocalOperators

/-- Scoped `Fintype` instance on subspaces of a subspace $X \subseteq F^n$ over a finite field. -/
noncomputable scoped instance instFintypeSubmoduleSub
    (F : Type*) [Field F] [Fintype F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    Fintype (Submodule F X) := by
  classical
  exact Fintype.ofInjective
    (fun Y : Submodule F X ↦ fun v : X ↦ decide (v ∈ Y))
    fun Y₁ Y₂ h ↦ by
      ext v
      have hv := congrFun h v
      simpa using hv

open scoped Papers.arxiv_2407_17796

/-- Classical filter on the finite lattice of subspaces of $X$. -/
noncomputable def subFilter {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (P : Submodule F X → Prop) :
    Finset (Submodule F X) :=
  @Finset.filter (Submodule F X) P (Classical.decPred P) Finset.univ

lemma mem_subFilter {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {X : Submodule F (Fin n → F)} {P : Submodule F X → Prop} {Z : Submodule F X} :
    Z ∈ subFilter X P ↔ P Z := by
  simp [subFilter]

/-- The standard basis vector in $\mathbb{C}[B_q(X)]$ indexed by $Y \in B_q(X)$. -/
noncomputable def stdVecSub (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (Y : Submodule F X) :
    Submodule F X → ℂ :=
  Pi.single Y 1

lemma stdVecSub_def (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (Y : Submodule F X) :
    stdVecSub F X Y = Pi.single Y 1 := rfl

@[simp, grind =] lemma stdVecSub_apply_self (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (Y : Submodule F X) :
    stdVecSub F X Y Y = 1 := by
  classical
  simp [stdVecSub]

@[simp, grind =] lemma stdVecSub_apply_of_ne (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) {Y Z : Submodule F X} (h : Z ≠ Y) :
    stdVecSub F X Y Z = 0 := by
  classical
  simp [stdVecSub, Pi.single_eq_of_ne h]

/-- The projection operator $I_{X, k} : \mathbb{C}[B_q(X)] \to \mathbb{C}[B_q(X)]$ onto
$\mathbb{C}[B_q(X, k)]$. -/
noncomputable def projOpSub (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) where
  toFun v Y := if Module.finrank F Y = k then v Y else 0
  map_add' u v := by ext Y; dsimp; split_ifs <;> simp
  map_smul' c v := by ext Y; dsimp; split_ifs <;> simp

lemma projOpSub_apply (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) (v : Submodule F X → ℂ) (Y : Submodule F X) :
    projOpSub F X k v Y = if Module.finrank F Y = k then v Y else 0 := rfl

@[simp, grind =] lemma projOpSub_stdVecSub (F : Type*) [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) (Y : Submodule F X) :
    projOpSub F X k (stdVecSub F X Y) =
      if Module.finrank F Y = k then stdVecSub F X Y else 0 := by
  ext Z
  dsimp [projOpSub]
  by_cases hZY : Z = Y
  · subst hZY; split_ifs <;> simp
  · rw [stdVecSub_apply_of_ne F X hZY]; split_ifs <;> simp [stdVecSub_apply_of_ne F X hZY]

/-- The $k$-th up operator $U_{X, k} : \mathbb{C}[B_q(X)] \to \mathbb{C}[B_q(X)]$. -/
noncomputable def upLevelOpSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) where
  toFun v Y :=
    if Module.finrank F Y = k + 1 then
      ∑ Z ∈ subFilter X (fun Z ↦ Z ≤ Y ∧ Module.finrank F Z = k), v Z
    else 0
  map_add' u v := by
    ext Y; dsimp; split_ifs
    · exact Finset.sum_add_distrib
    · simp
  map_smul' c v := by
    ext Y; dsimp; split_ifs
    · simp [Finset.mul_sum]
    · simp

private lemma sum_stdVecSub_apply (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (P : Submodule F X → Prop) (W : Submodule F X)
    [Decidable (P W)] :
    (∑ Z ∈ subFilter X P, stdVecSub F X Z) W = if P W then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hPW : P W
  · rw [Finset.sum_eq_single W]
    · simp [hPW]
    · intro Z _ hZW; exact stdVecSub_apply_of_ne F X (Ne.symm hZW)
    · intro hm; exact absurd (mem_subFilter.mpr hPW) hm
  · simp only [hPW, ↓reduceIte]
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    have hZW : W ≠ Z := fun h ↦ hPW (h ▸ mem_subFilter.mp hZ)
    exact stdVecSub_apply_of_ne F X hZW

private lemma levelOpSub_stdVecSub_aux (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (R : Submodule F X → Submodule F X → Prop)
    (p q : Submodule F X → Prop) [DecidablePred p] [DecidablePred q] (Y : Submodule F X) :
    (fun W : Submodule F X ↦
      if q W then ∑ Z ∈ subFilter X (fun Z ↦ R Z W ∧ p Z), stdVecSub F X Y Z else 0) =
    if p Y then ∑ Z ∈ subFilter X (fun Z ↦ R Y Z ∧ q Z), stdVecSub F X Z else 0 := by
  classical
  ext W
  by_cases hpY : p Y
  · simp only [hpY, ↓reduceIte, sum_stdVecSub_apply]
    by_cases hqW : q W
    · simp only [hqW, ↓reduceIte, and_true]
      by_cases hRYW : R Y W
      · rw [Finset.sum_eq_single Y]
        · simp [hRYW]
        · intro Z _ hZY; exact stdVecSub_apply_of_ne F X hZY
        · intro hm; exact absurd (mem_subFilter.mpr ⟨hRYW, hpY⟩) hm
      · simp only [hRYW, ↓reduceIte]
        refine Finset.sum_eq_zero fun Z hZ ↦ ?_
        have hZY : Z ≠ Y := fun h ↦ hRYW (h ▸ (mem_subFilter.mp hZ).1)
        exact stdVecSub_apply_of_ne F X hZY
    · simp [hqW]
  · simp only [hpY, ↓reduceIte, Pi.zero_apply]
    split_ifs with hqW
    · refine Finset.sum_eq_zero fun Z hZ ↦ ?_
      have hZY : Z ≠ Y := fun h ↦ hpY (h ▸ (mem_subFilter.mp hZ).2)
      exact stdVecSub_apply_of_ne F X hZY
    · rfl

lemma upLevelOpSub_stdVecSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) (Y : Submodule F X) :
    upLevelOpSub F X k (stdVecSub F X Y) =
      if Module.finrank F Y = k then
        ∑ Z ∈ subFilter X (fun Z ↦ Y ≤ Z ∧ Module.finrank F Z = k + 1), stdVecSub F X Z
      else 0 :=
  levelOpSub_stdVecSub_aux F X (· ≤ ·) (fun Z ↦ Module.finrank F Z = k)
    (fun W ↦ Module.finrank F W = k + 1) Y

/-- The up operator $U_X = \sum_{k=0}^{\dim X} U_{X, k}$ on $\mathbb{C}[B_q(X)]$. -/
noncomputable def upOpSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) :=
  ∑ k ∈ Finset.range (Module.finrank F X + 1), upLevelOpSub F X k

lemma upOpSub_stdVecSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (Y : Submodule F X) :
    upOpSub F X (stdVecSub F X Y) =
      ∑ Z ∈ subFilter X (fun Z ↦ Y ≤ Z ∧ Module.finrank F Z = Module.finrank F Y + 1),
        stdVecSub F X Z := by
  have hle : Module.finrank F Y ≤ Module.finrank F X := Submodule.finrank_le Y
  rw [upOpSub, LinearMap.sum_apply]
  simp_rw [upLevelOpSub_stdVecSub]
  rw [Finset.sum_eq_single (Module.finrank F Y)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem

/-- The $k$-th down operator $D_{X, k} : \mathbb{C}[B_q(X)] \to \mathbb{C}[B_q(X)]$. -/
noncomputable def downLevelOpSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) where
  toFun v Y :=
    if Module.finrank F Y + 1 = k then
      ∑ Z ∈ subFilter X (fun Z ↦ Y ≤ Z ∧ Module.finrank F Z = k), v Z
    else 0
  map_add' u v := by
    ext Y; dsimp; split_ifs
    · exact Finset.sum_add_distrib
    · simp
  map_smul' c v := by
    ext Y; dsimp; split_ifs
    · simp [Finset.mul_sum]
    · simp

lemma downLevelOpSub_apply (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) (v : Submodule F X → ℂ) (Y : Submodule F X) :
    downLevelOpSub F X k v Y =
      if Module.finrank F Y + 1 = k then
        ∑ Z ∈ subFilter X (fun Z ↦ Y ≤ Z ∧ Module.finrank F Z = k), v Z
      else 0 := rfl

lemma downLevelOpSub_stdVecSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) (Y : Submodule F X) :
    downLevelOpSub F X k (stdVecSub F X Y) =
      if Module.finrank F Y = k then
        ∑ Z ∈ subFilter X (fun Z ↦ Z ≤ Y ∧ Module.finrank F Z + 1 = k), stdVecSub F X Z
      else 0 :=
  levelOpSub_stdVecSub_aux F X (fun Z W ↦ W ≤ Z) (fun Z ↦ Module.finrank F Z = k)
    (fun W ↦ Module.finrank F W + 1 = k) Y

/-- The down operator $D_X = \sum_{k=0}^{\dim X} D_{X, k}$ on $\mathbb{C}[B_q(X)]$. -/
noncomputable def downOpSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) :=
  ∑ k ∈ Finset.range (Module.finrank F X + 1), downLevelOpSub F X k

lemma downOpSub_stdVecSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (Y : Submodule F X) :
    downOpSub F X (stdVecSub F X Y) =
      ∑ Z ∈ subFilter X (fun Z ↦ Z ≤ Y ∧ Module.finrank F Y = Module.finrank F Z + 1),
        stdVecSub F X Z := by
  have hle : Module.finrank F Y ≤ Module.finrank F X := Submodule.finrank_le Y
  rw [downOpSub, LinearMap.sum_apply]
  simp_rw [downLevelOpSub_stdVecSub]
  rw [Finset.sum_eq_single (Module.finrank F Y)]
  · simp only [↓reduceIte]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Z; simp [subFilter, eq_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem

/-- The weighted adjacency operator $\mathcal{A}_X : \mathbb{C}[B_q(X)] \to \mathbb{C}[B_q(X)]$
associated with $B_q(X)$ and parameter $\varphi$. -/
noncomputable def adjOpSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (φ : ℝ) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) := by
  classical
  exact Matrix.mulVecLin <| Matrix.of fun Y Z : Submodule F X ↦
    if Z ≤ Y ∧ Module.finrank F Y = Module.finrank F Z + 1 then (1 : ℂ)
    else if Y ≤ Z ∧ Module.finrank F Z = Module.finrank F Y + 1 then
      ((φ * (Fintype.card F : ℝ) ^ Module.finrank F Y : ℝ) : ℂ)
    else if Y = Z then
      (((φ - 1) / ((Fintype.card F : ℝ) - 1) *
        (Fintype.card F : ℝ) ^ Module.finrank F Y : ℝ) : ℂ)
    else 0

/-- The dual adjacency operator $\mathcal{A}_X^* : \mathbb{C}[B_q(X)] \to \mathbb{C}[B_q(X)]$
acting diagonally by $q^{-\dim Y}$ on $\mathbb{C}[B_q(X)]$. -/
noncomputable def dualAdjOpSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) :
    (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ) :=
  Matrix.mulVecLin
    (Matrix.diagonal fun Y : Submodule F X ↦
      ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ))

@[simp, grind =] lemma dualAdjOpSub_stdVecSub (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (Y : Submodule F X) :
    dualAdjOpSub F X (stdVecSub F X Y) =
      ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) • stdVecSub F X Y := by
  classical
  ext Z
  simp only [dualAdjOpSub, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, stdVecSub, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hZY
  · subst hZY; simp
  · simp [hZY]

/-- The canonical $\mathbb{C}$-linear isomorphism
$\mu(X) : \mathbb{C}[B_q(k)] \xrightarrow{\sim} \mathbb{C}[B_q(X)]$ induced by
$\tau(X) : F^k \xrightarrow{\sim} X$. -/
noncomputable def schubertVecEquiv (F : Type*) [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) :
    (Submodule F (Fin k → F) → ℂ) ≃ₗ[ℂ] (Submodule F X → ℂ) where
  toFun v Z := v ((schubertSubmoduleMap X hk).symm Z)
  invFun w Y := w (schubertSubmoduleMap X hk Y)
  left_inv v := by ext Y; simp
  right_inv w := by ext Z; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma schubertVecEquiv_stdVec (F : Type*) [Field F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (Y : Submodule F (Fin k → F)) :
    schubertVecEquiv F X hk (stdVec F Y) = stdVecSub F X (schubertSubmoduleMap X hk Y) := by
  ext Z
  dsimp only [schubertVecEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hZY : Z = schubertSubmoduleMap X hk Y
  · subst hZY
    simp [stdVec_apply_self, stdVecSub_apply_self]
  · have hZY' : (schubertSubmoduleMap X hk).symm Z ≠ Y :=
      fun h ↦ hZY ((OrderIso.symm_apply_eq (schubertSubmoduleMap X hk)).mp h)
    rw [stdVec_apply_of_ne F hZY', stdVecSub_apply_of_ne F X hZY]

private lemma schubertVecEquiv_intertwine_of_stdVec (F : Type*) [Field F] [Finite F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (T₁ : (Submodule F (Fin k → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin k → F) → ℂ))
    (T₂ : (Submodule F X → ℂ) →ₗ[ℂ] (Submodule F X → ℂ))
    (hstd : ∀ Y : Submodule F (Fin k → F),
      schubertVecEquiv F X hk (T₁ (stdVec F Y)) =
        T₂ (stdVecSub F X (schubertSubmoduleMap X hk Y)))
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (T₁ v) = T₂ (schubertVecEquiv F X hk v) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, schubertVecEquiv_stdVec, hstd]

private lemma schubertVecEquiv_sum_filter (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (P : Submodule F (Fin k → F) → Prop)
    (Q : Submodule F X → Prop)
    (hPQ : ∀ Z : Submodule F (Fin k → F), P Z ↔ Q (schubertSubmoduleMap X hk Z)) :
    schubertVecEquiv F X hk (∑ Z ∈ geomFilter F k P, stdVec F Z) =
      ∑ W ∈ subFilter X Q, stdVecSub F X W := by
  let e := schubertSubmoduleMap X hk
  rw [map_sum]
  simp only [schubertVecEquiv_stdVec]
  refine Finset.sum_bij (fun Z _ ↦ e Z) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro Z hZ
    rw [mem_geomFilter] at hZ
    exact mem_subFilter.mpr ((hPQ Z).mp hZ)
  · intro Z₁ _ Z₂ _ h; exact e.injective h
  · intro W hW
    refine ⟨e.symm W, ?_, e.apply_symm_apply W⟩
    rw [mem_geomFilter, hPQ, e.apply_symm_apply]
    exact mem_subFilter.mp hW

theorem schubertVecEquiv_upOp (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (upOp F k v) =
      upOpSub F X (schubertVecEquiv F X hk v) := by
  refine schubertVecEquiv_intertwine_of_stdVec F X hk _ _ (fun Y ↦ ?_) v
  rw [upOp_stdVec, upOpSub_stdVecSub]
  refine schubertVecEquiv_sum_filter F X hk _ _ fun Z ↦ ?_
  rw [(schubertSubmoduleMap X hk).map_rel_iff, finrank_schubertSubmoduleMap,
    finrank_schubertSubmoduleMap]

theorem schubertVecEquiv_downLevelOp (F : Type*) [Field F] [Fintype F] {n k m : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (downLevelOp F k m v) =
      downLevelOpSub F X m (schubertVecEquiv F X hk v) := by
  refine schubertVecEquiv_intertwine_of_stdVec F X hk _ _ (fun Y ↦ ?_) v
  rw [downLevelOp_stdVec, downLevelOpSub_stdVecSub, finrank_schubertSubmoduleMap]
  split_ifs with hYm
  · refine schubertVecEquiv_sum_filter F X hk _ _ fun Z ↦ ?_
    rw [(schubertSubmoduleMap X hk).map_rel_iff, finrank_schubertSubmoduleMap]
  · simp

theorem schubertVecEquiv_downOp (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (downOp F k v) =
      downOpSub F X (schubertVecEquiv F X hk v) := by
  refine schubertVecEquiv_intertwine_of_stdVec F X hk _ _ (fun Y ↦ ?_) v
  rw [downOp_stdVec, downOpSub_stdVecSub]
  refine schubertVecEquiv_sum_filter F X hk _ _ fun Z ↦ ?_
  rw [(schubertSubmoduleMap X hk).map_rel_iff, finrank_schubertSubmoduleMap,
    finrank_schubertSubmoduleMap]

theorem schubertVecEquiv_projOp (F : Type*) [Field F] [Finite F] {n k m : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (projOp F k m v) =
      projOpSub F X m (schubertVecEquiv F X hk v) := by
  refine schubertVecEquiv_intertwine_of_stdVec F X hk _ _ (fun Y ↦ ?_) v
  rw [projOp_stdVec, projOpSub_stdVecSub, finrank_schubertSubmoduleMap]
  split_ifs <;> simp

theorem schubertVecEquiv_adjOp (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k) (φ : ℝ)
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (adjOp F k φ v) =
      adjOpSub F X φ (schubertVecEquiv F X hk v) := by
  classical
  let e := schubertSubmoduleMap X hk
  refine schubertVecEquiv_intertwine_of_stdVec F X hk _ _ (fun Y ↦ ?_) v
  rw [adjOp_stdVec, map_sum]
  simp only [map_smul, schubertVecEquiv_stdVec]
  have hsub : adjOpSub F X φ (stdVecSub F X (e Y)) =
      ∑ W : Submodule F X,
        (if e Y ≤ W ∧ Module.finrank F W = Module.finrank F (e Y) + 1 then (1 : ℂ)
         else if W ≤ e Y ∧ Module.finrank F (e Y) = Module.finrank F W + 1 then
           ((φ * (Fintype.card F : ℝ) ^ Module.finrank F W : ℝ) : ℂ)
         else if W = e Y then
           (((φ - 1) / ((Fintype.card F : ℝ) - 1) *
             (Fintype.card F : ℝ) ^ Module.finrank F W : ℝ) : ℂ)
         else 0) • stdVecSub F X W := by
    ext U
    simp only [adjOpSub, stdVecSub, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (e Y), Finset.sum_eq_single U]
    · by_cases hUY : U = e Y
      · subst hUY; simp
      · simp [hUY]
    · intro W _ hWU; simp [hWU]
    · intro hm; exact absurd (Finset.mem_univ U) hm
    · intro W _ hWY; simp [hWY]
    · intro hm; exact absurd (Finset.mem_univ (e Y)) hm
  rw [hsub, ← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  congr 1
  dsimp only [e, RelIso.coe_fn_toEquiv]
  simp only [(schubertSubmoduleMap X hk).map_rel_iff, (schubertSubmoduleMap X hk).injective.eq_iff,
    finrank_schubertSubmoduleMap, weightedAdjMatrix_apply]
  split_ifs with hYZ hZY heq
  · rw [weightedAdjReal_of_cov_left F φ hYZ.1 hYZ.2]; simp
  · rw [weightedAdjReal_of_cov_right F φ hZY.1 hZY.2]
  · subst heq; rw [weightedAdjReal_self]
  · rw [weightedAdjReal_of_unrelated F φ hYZ hZY heq]; simp

theorem schubertVecEquiv_dualAdjOp (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (X : Submodule F (Fin n → F)) (hk : Module.finrank F X = k)
    (v : Submodule F (Fin k → F) → ℂ) :
    schubertVecEquiv F X hk (dualAdjOp F k v) =
      dualAdjOpSub F X (schubertVecEquiv F X hk v) := by
  refine schubertVecEquiv_intertwine_of_stdVec F X hk _ _ (fun Y ↦ ?_) v
  simp only [dualAdjOp_stdVec, dualAdjOpSub_stdVecSub, finrank_schubertSubmoduleMap, map_smul,
    schubertVecEquiv_stdVec]

end LocalOperators

end Papers.arxiv_2407_17796
