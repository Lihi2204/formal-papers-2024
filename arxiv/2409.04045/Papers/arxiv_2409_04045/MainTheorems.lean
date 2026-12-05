module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, "Extending a result of
   Carlitz and McConnel to polynomials which are not permutations", arXiv:2409.04045 (v1),
   https://arxiv.org/abs/2409.04045v1. Original paper copyright (c) 2024 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel

/-!
# Direction-Ratio Lower Bounds and Permutation Criterion (`arXiv:2409.04045`, Section 2)

Formalization of the two main theorems of Section 2 (`\label{main}` and `\label{main2}`) of
Bence Csajbók, *Extending a result of Carlitz and McConnel to polynomials which are not
permutations* (`main.tex`, `arXiv:2409.04045v1`).

Let $F$ be a finite field of cardinality $q = |F|$ and $f : F \to F$ (or $f \in F[X]$) with
direction set $D_f = \{(f(x) - f(y)) / (x - y) : x \neq y\}$.
1. **Direction-ratio lower bound (`\label{main}`)**: if the affine line $y = m x + b$ meets the
   graph of $f$ in $k$ points with $1 < k < q$, then
   $$|(D_f - m)^{-1}(D_f - m)| \ge q - k + 2.$$
   Here $A^{-1}$ denotes `FiniteField.nonzeroInvSet A` (excluding $0^{-1}$) and product sets use
   `Pointwise` multiplication `A * B`.
2. **Permutation criterion (`\label{main2}`)**: if $f \in F[X]$ has degree $0 < k < q$ and
   $|D_f^{-1} D_f| < q - k + 2$, then $f$ is a permutation polynomial of $F$.

## Main declarations

* `Papers.arxiv_2409_04045.directionSet_sub_mul_sub`: affine shear invariance of
  `FiniteField.directionSet` under subtracting `m * x + b`.
* `Papers.arxiv_2409_04045.directionSet_comp_add`: translation invariance of
  `FiniteField.directionSet` under precomposing with `x + a`.
* `Papers.arxiv_2409_04045.ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount_fun`:
  function-level lower bound `Nat.card F - k + 2 ≤ |(D_f - m)⁻¹ (D_f - m)|` when a line meets
  the graph of `f` in `1 < k < Nat.card F` points.
* `Papers.arxiv_2409_04045.ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount`:
  polynomial form of `\label{main}`.
* `Papers.arxiv_2409_04045.isPermutation_of_ncard_directionSet_ratio_lt`:
  permutation polynomial criterion (`Polynomial.IsPermutation`) for `0 < deg f < Nat.card F`
  when `|D_f⁻¹ D_f| < Nat.card F - deg f + 2` (`\label{main2}`).
* `Papers.arxiv_2409_04045.bijective_eval_of_ncard_directionSet_ratio_lt`:
  explicit bijectivity form of `\label{main2}`.

## Source correspondence

* `main.tex` (`arXiv:2409.04045v1`, Section 2, lines 165–223):
  * Affine shift identities (`lines 181–182`):
    `Papers.arxiv_2409_04045.directionSet_sub_mul_sub`,
    `Papers.arxiv_2409_04045.directionSet_comp_add`.
  * `\label{main}` (`lines 169–213`):
    `Papers.arxiv_2409_04045.ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount_fun`,
    `Papers.arxiv_2409_04045.ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount`.
  * `\label{main2}` (`lines 215–223`):
    `Papers.arxiv_2409_04045.isPermutation_of_ncard_directionSet_ratio_lt`,
    `Papers.arxiv_2409_04045.bijective_eval_of_ncard_directionSet_ratio_lt`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2409_04045

section AffineShifts

variable {F : Type*} [Field F]

/-- Subtracting an affine function `x ↦ m * x + b` shifts `FiniteField.directionSet f` by
`-m`. -/
theorem directionSet_sub_mul_sub (f : F → F) (m b : F) :
    FiniteField.directionSet (fun x ↦ f x - m * x - b) =
      (fun d ↦ d - m) '' FiniteField.directionSet f := by
  have hfun : (fun x ↦ f x - m * x - b) = (fun x ↦ 1 * f x + (-m) * x + (-b)) := by
    ext x
    ring
  rw [hfun, FiniteField.directionSet_affine 1 (-m) (-b) f]
  congr 1
  ext d
  ring

/-- Precomposing `g : F → F` with an additive translation `x ↦ x + a` preserves
`FiniteField.directionSet g`. -/
theorem directionSet_comp_add (g : F → F) (a : F) :
    FiniteField.directionSet (fun x ↦ g (x + a)) = FiniteField.directionSet g := by
  have hfun : (fun x ↦ g (x + a)) = (fun x ↦ g (1 * x + a)) := by
    ext x
    rw [one_mul]
  rw [hfun, FiniteField.directionSet_comp_affine one_ne_zero a g]
  simp

end AffineShifts

section MainTheorems

private lemma div_mem_nonzeroInvSet_directionSet {F : Type*} [Field F] {h : F → F}
    (hh0 : h 0 = 0) {x : F} (hx0 : x ≠ 0) (hhx : h x ≠ 0) :
    x / h x ∈ FiniteField.nonzeroInvSet (FiniteField.directionSet h) := by
  rw [FiniteField.mem_nonzeroInvSet]
  refine ⟨div_ne_zero hx0 hhx, ?_⟩
  rw [inv_div, FiniteField.mem_directionSet]
  exact ⟨x, 0, hx0, by rw [hh0, sub_zero, sub_zero]⟩

private lemma ncard_compl_ratioSet_le {F : Type*} [Field F] [Finite F] {h : F → F} {k : ℕ}
    (hh0 : h 0 = 0) (hk1 : 1 < k) {x₀ r₁ : F} (hx0 : h x₀ ≠ 0) (hr₁_ne : r₁ ≠ 0)
    (hr₁_root : h r₁ = 0) (hR_card : ({r : F | r ≠ 0 ∧ h r = 0} : Set F).ncard = k - 1) :
    (Set.univ \ {z : F | ∃ x y : F, h x ≠ 0 ∧ h y = 0 ∧ x / (x - y) = z}).ncard ≤ k - 1 := by
  let R : Set F := {r : F | r ≠ 0 ∧ h r = 0}
  let H : Set F := {z : F | ∃ x y : F, h x ≠ 0 ∧ h y = 0 ∧ x / (x - y) = z}
  have hx0_ne : x₀ ≠ 0 := fun h0 ↦ hx0 (h0 ▸ hh0)
  have h0_notMem_H : (0 : F) ∉ H := by
    rintro ⟨x, y, hhx, hhy, hdiv⟩
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hhx (heq ▸ hhy)
    have hx0' : x = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hsub_ne
    exact hhx (hx0' ▸ hh0)
  have h1_mem_H : (1 : F) ∈ H :=
    ⟨x₀, 0, hx0, hh0, by rw [sub_zero, div_self hx0_ne]⟩
  let S : Set F := {α : F | α ∉ H ∧ α ≠ 0 ∧ α ≠ 1}
  have hcompl_eq : Set.univ \ H = insert (0 : F) S := by
    ext α
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_ofPred_eq, S]
    constructor
    · intro hnot
      rcases eq_or_ne α 0 with rfl | hα0
      · exact Or.inl rfl
      · exact Or.inr ⟨hnot, hα0, fun hα1 ↦ hnot (hα1 ▸ h1_mem_H)⟩
    · rintro (rfl | ⟨hnot, _, _⟩)
      · exact h0_notMem_H
      · exact hnot
  let φ : F → F := fun α ↦ r₁ * α / (α - 1)
  have hφ_maps : Set.MapsTo φ S (R \ {r₁}) := by
    rintro α ⟨hαH, hα0, hα1⟩
    have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hφ_sub : φ α - r₁ = r₁ / (α - 1) := by
      dsimp [φ]
      field_simp [hα_sub]
      ring
    have hφ_sub_ne : φ α - r₁ ≠ 0 := by
      rw [hφ_sub]
      exact div_ne_zero hr₁_ne hα_sub
    have hφ_ratio : φ α / (φ α - r₁) = α := by
      rw [hφ_sub]
      dsimp [φ]
      field_simp [hr₁_ne, hα_sub]
    have hφ_root : h (φ α) = 0 := by
      by_contra hne
      exact hαH ⟨φ α, r₁, hne, hr₁_root, hφ_ratio⟩
    have hφ_ne0 : φ α ≠ 0 := div_ne_zero (mul_ne_zero hr₁_ne hα0) hα_sub
    have hφ_ne_r1 : φ α ≠ r₁ := sub_ne_zero.mp hφ_sub_ne
    exact ⟨⟨hφ_ne0, hφ_root⟩, Set.mem_singleton_iff.not.mpr hφ_ne_r1⟩
  have hφ_inj : Set.InjOn φ S := by
    rintro α₁ ⟨_, _, hα₁1⟩ α₂ ⟨_, _, hα₂1⟩ hfeq
    have h₁ : α₁ - 1 ≠ 0 := sub_ne_zero.mpr hα₁1
    have h₂ : α₂ - 1 ≠ 0 := sub_ne_zero.mpr hα₂1
    have hdiff : (φ α₁ - φ α₂) * ((α₁ - 1) * (α₂ - 1)) = r₁ * (α₂ - α₁) := by
      dsimp [φ]
      field_simp [h₁, h₂]
      ring
    rw [hfeq, sub_self, zero_mul] at hdiff
    have h0 : α₂ - α₁ = 0 := (mul_eq_zero.mp hdiff.symm).resolve_left hr₁_ne
    exact (sub_eq_zero.mp h0).symm
  have hS_le : S.ncard ≤ k - 2 := by
    have himg : (φ '' S).ncard = S.ncard := hφ_inj.ncard_image
    have hle : (φ '' S).ncard ≤ (R \ {r₁}).ncard :=
      Set.ncard_le_ncard (Set.image_subset_iff.mpr hφ_maps) (Set.toFinite _)
    have hr₁_mem : r₁ ∈ R := ⟨hr₁_ne, hr₁_root⟩
    rw [himg, Set.ncard_sdiff_singleton_of_mem hr₁_mem, hR_card] at hle
    omega
  have h0_notMem_S : (0 : F) ∉ S := fun h0 ↦ h0.2.1 rfl
  rw [hcompl_eq, Set.ncard_insert_of_notMem h0_notMem_S (Set.toFinite S)]
  omega

private lemma ncard_directionSet_ratio_ge_of_root_zero
    {F : Type*} [Field F] [Finite F] {h : F → F} {k : ℕ}
    (hh0 : h 0 = 0) (hk1 : 1 < k) (hkq : k < Nat.card F)
    (hh_card : {x : F | h x = 0}.ncard = k) :
    Nat.card F - k + 2 ≤
      (FiniteField.nonzeroInvSet (FiniteField.directionSet h) *
        FiniteField.directionSet h).ncard := by
  have hx0_exists : ∃ x₀ : F, h x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have huniv : {x : F | h x = 0} = Set.univ := by
      ext x
      simp [hnone x]
    rw [huniv, Set.ncard_univ] at hh_card
    omega
  obtain ⟨x₀, hx0⟩ := hx0_exists
  have hx0_ne : x₀ ≠ 0 := fun h0 ↦ hx0 (h0 ▸ hh0)
  let R : Set F := {r : F | r ≠ 0 ∧ h r = 0}
  have h0_notMem_R : (0 : F) ∉ R := fun h0 ↦ h0.1 rfl
  have hR_insert : insert (0 : F) R = {x : F | h x = 0} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, R]
    constructor
    · rintro (rfl | ⟨_, hx⟩)
      · exact hh0
      · exact hx
    · intro hx
      rcases eq_or_ne x 0 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, hx⟩
  have hR_card : R.ncard = k - 1 := by
    have h1 := Set.ncard_insert_of_notMem h0_notMem_R (Set.toFinite R)
    rw [hR_insert, hh_card] at h1
    omega
  have hR_ne : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨r₁, hr₁_ne, hr₁_root⟩ := hR_ne
  let H : Set F := {z : F | ∃ x y : F, h x ≠ 0 ∧ h y = 0 ∧ x / (x - y) = z}
  have hH_sub :
      H ⊆ FiniteField.nonzeroInvSet (FiniteField.directionSet h) *
        FiniteField.directionSet h := by
    rintro z ⟨x, y, hhx, hhy, rfl⟩
    have hx_ne0 : x ≠ 0 := fun h0 ↦ hhx (h0 ▸ hh0)
    have hxy : x ≠ y := fun heq ↦ hhx (heq ▸ hhy)
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hc := div_mem_nonzeroInvSet_directionSet hh0 hx_ne0 hhx
    have hd : (h x - h y) / (x - y) ∈ FiniteField.directionSet h := by
      rw [FiniteField.mem_directionSet]
      exact ⟨x, y, hxy, rfl⟩
    refine Set.mem_mul.mpr ⟨x / h x, hc, (h x - h y) / (x - y), hd, ?_⟩
    rw [hhy, sub_zero]
    field_simp [hhx, hsub_ne]
  have h0_dir : (0 : F) ∈ FiniteField.directionSet h := by
    rw [FiniteField.mem_directionSet]
    exact ⟨r₁, 0, hr₁_ne, by rw [hr₁_root, hh0, sub_zero, zero_div]⟩
  have h0_prod : (0 : F) ∈
      FiniteField.nonzeroInvSet (FiniteField.directionSet h) * FiniteField.directionSet h :=
    Set.mem_mul.mpr
      ⟨x₀ / h x₀, div_mem_nonzeroInvSet_directionSet hh0 hx0_ne hx0, 0, h0_dir, mul_zero _⟩
  have h0_notMem_H : (0 : F) ∉ H := by
    rintro ⟨x, y, hhx, hhy, hdiv⟩
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hhx (heq ▸ hhy)
    have hx0' : x = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hsub_ne
    exact hhx (hx0' ▸ hh0)
  have hprod_ge :
      H.ncard + 1 ≤
        (FiniteField.nonzeroInvSet (FiniteField.directionSet h) *
          FiniteField.directionSet h).ncard := by
    have hsub_ins :
        insert (0 : F) H ⊆
          FiniteField.nonzeroInvSet (FiniteField.directionSet h) *
            FiniteField.directionSet h :=
      Set.insert_subset_iff.mpr ⟨h0_prod, hH_sub⟩
    have hle := Set.ncard_le_ncard hsub_ins (Set.toFinite _)
    rwa [Set.ncard_insert_of_notMem h0_notMem_H (Set.toFinite H)] at hle
  have hcompl_le : (Set.univ \ H).ncard ≤ k - 1 :=
    ncard_compl_ratioSet_le hh0 hk1 hx0 hr₁_ne hr₁_root hR_card
  have hsum_card : H.ncard + (Set.univ \ H).ncard = Nat.card F := by
    rw [← Set.compl_eq_univ_sdiff]
    exact Set.ncard_add_ncard_compl H
  omega

/-- Function-level form of the direction-ratio lower bound: if the line `y = m * x + b` meets the
graph of `f : F → F` over a finite field `F` in `k` points with `1 < k < Nat.card F`, then
`Nat.card F - k + 2 ≤ (nonzeroInvSet ((fun d ↦ d - m) '' directionSet f) *
((fun d ↦ d - m) '' directionSet f)).ncard`. -/
theorem ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount_fun
    {F : Type*} [Field F] [Finite F] (f : F → F) (m b : F) {k : ℕ}
    (hk1 : 1 < k) (hkq : k < Nat.card F)
    (hk : FiniteField.lineIntersectionCount f m b = k) :
    Nat.card F - k + 2 ≤
      (FiniteField.nonzeroInvSet ((fun d ↦ d - m) '' FiniteField.directionSet f) *
        ((fun d ↦ d - m) '' FiniteField.directionSet f)).ncard := by
  let g : F → F := fun x ↦ f x - m * x - b
  have hg_eq : {x : F | g x = 0} = {x : F | f x - m * x = b} := by
    ext x
    simp [g, sub_eq_zero]
  have hg_card : {x : F | g x = 0}.ncard = k := by
    rw [hg_eq, ← FiniteField.lineIntersectionCount_def, hk]
  have hg_ne : {x : F | g x = 0}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a, ha⟩ := hg_ne
  let h : F → F := fun x ↦ g (x + a)
  have hh0 : h 0 = 0 := by
    simpa [h] using ha
  have hh_img : (fun x : F ↦ x + a) '' {x : F | h x = 0} = {y : F | g y = 0} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, h]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨y - a, by simpa using hy, sub_add_cancel y a⟩⟩
  have hh_card : {x : F | h x = 0}.ncard = k := by
    rw [← hg_card, ← hh_img, Set.ncard_image_of_injective _ (add_left_injective a)]
  have hh_dir :
      FiniteField.directionSet h = (fun d ↦ d - m) '' FiniteField.directionSet f := by
    dsimp [h]
    rw [directionSet_comp_add g a]
    exact directionSet_sub_mul_sub f m b
  rw [← hh_dir]
  exact ncard_directionSet_ratio_ge_of_root_zero hh0 hk1 hkq hh_card

/-- Over a finite field `F`, if the affine line `y = m * x + b` meets the graph of
`f : Polynomial F` in `k` points with `1 < k < Nat.card F`, then
`Nat.card F - k + 2 ≤ (nonzeroInvSet ((fun d ↦ d - m) '' directionSet (fun x ↦ f.eval x)) *
((fun d ↦ d - m) '' directionSet (fun x ↦ f.eval x))).ncard`. -/
theorem ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount
    {F : Type*} [Field F] [Finite F] (f : Polynomial F) (m b : F) {k : ℕ}
    (hk1 : 1 < k) (hkq : k < Nat.card F)
    (hk : FiniteField.lineIntersectionCount (fun x ↦ f.eval x) m b = k) :
    Nat.card F - k + 2 ≤
      (FiniteField.nonzeroInvSet
          ((fun d ↦ d - m) '' FiniteField.directionSet (fun x ↦ f.eval x)) *
        ((fun d ↦ d - m) '' FiniteField.directionSet (fun x ↦ f.eval x))).ncard :=
  ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount_fun
    (fun x ↦ f.eval x) m b hk1 hkq hk

/-- Over a finite field `F`, if `f : Polynomial F` has degree `0 < k < Nat.card F` and
`(nonzeroInvSet (directionSet (fun x ↦ f.eval x)) *
directionSet (fun x ↦ f.eval x)).ncard < Nat.card F - k + 2`, then `f.IsPermutation`. -/
theorem isPermutation_of_ncard_directionSet_ratio_lt
    {F : Type*} [Field F] [Finite F] {f : Polynomial F} {k : ℕ}
    (hdeg : f.natDegree = k) (hk0 : 0 < k) (hkq : k < Nat.card F)
    (hlt :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet (fun x ↦ f.eval x)) *
        FiniteField.directionSet (fun x ↦ f.eval x)).ncard < Nat.card F - k + 2) :
    f.IsPermutation := by
  classical
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · have hform : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hc1_ne : f.coeff 1 ≠ 0 := by
      rw [← hdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    rw [hform]
    exact (isUnit_iff_ne_zero.mpr hc1_ne).isPermutation_C_mul_X_add_C (f.coeff 0)
  · by_contra hnot
    rw [Polynomial.isPermutation_iff_injective] at hnot
    simp only [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨x, y, heval, hxy⟩ := hnot
    let c : F := f.eval x
    let m : ℕ := FiniteField.lineIntersectionCount (fun z ↦ f.eval z) 0 c
    have hm_ge : 2 ≤ m := by
      have hsub : ({x, y} : Set F) ⊆ {z : F | f.eval z - 0 * z = c} := by
        intro z hz
        rcases hz with rfl | rfl
        · simp [c]
        · simp [c, heval]
      have hpair : ({x, y} : Set F).ncard = 2 := Set.ncard_pair hxy
      rw [← hpair]
      change ({x, y} : Set F).ncard ≤ FiniteField.lineIntersectionCount (fun z ↦ f.eval z) 0 c
      rw [FiniteField.lineIntersectionCount_def]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hm_le : m ≤ k := by
      let g : Polynomial F := f - Polynomial.C c
      have hg_ne : g ≠ 0 := by
        intro h0
        have hf_eq : f = Polynomial.C c := sub_eq_zero.mp h0
        have hdeg0 : f.natDegree = 0 := by rw [hf_eq, Polynomial.natDegree_C]
        omega
      have hg_deg : g.natDegree = k := by
        dsimp [g]
        rw [Polynomial.natDegree_sub_C, hdeg]
      have hsub : {z : F | f.eval z - 0 * z = c} ⊆ (g.roots.toFinset : Set F) := by
        intro z hz
        simp only [Set.mem_ofPred_eq, zero_mul, sub_zero] at hz
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg_ne,
          Polynomial.IsRoot.def, g, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
        exact hz
      have hle1 : m ≤ (g.roots.toFinset : Set F).ncard := by
        dsimp [m]
        rw [FiniteField.lineIntersectionCount_def]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hle1
      have hle2 : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
      have hle3 : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
      omega
    have hge := ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount
      f 0 c (by omega) (by omega) (rfl : FiniteField.lineIntersectionCount _ 0 c = m)
    have himg0 :
        (fun d : F ↦ d - 0) '' FiniteField.directionSet (fun z ↦ f.eval z) =
          FiniteField.directionSet (fun z ↦ f.eval z) := by
      simp
    rw [himg0] at hge
    omega

/-- Explicit evaluation-bijectivity form of
`Papers.arxiv_2409_04045.isPermutation_of_ncard_directionSet_ratio_lt`: over a finite
field `F`, if `f : Polynomial F` has degree `0 < k < Nat.card F` and
`(nonzeroInvSet (directionSet (fun x ↦ f.eval x)) *
directionSet (fun x ↦ f.eval x)).ncard < Nat.card F - k + 2`, then `fun x ↦ f.eval x` is
bijective. -/
theorem bijective_eval_of_ncard_directionSet_ratio_lt
    {F : Type*} [Field F] [Finite F] {f : Polynomial F} {k : ℕ}
    (hdeg : f.natDegree = k) (hk0 : 0 < k) (hkq : k < Nat.card F)
    (hlt :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet (fun x ↦ f.eval x)) *
        FiniteField.directionSet (fun x ↦ f.eval x)).ncard < Nat.card F - k + 2) :
    Function.Bijective (fun x ↦ f.eval x) :=
  Polynomial.isPermutation_iff.mp
    (isPermutation_of_ncard_directionSet_ratio_lt hdeg hk0 hkq hlt)

end MainTheorems

end Papers.arxiv_2409_04045
