module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v2,
   https://arxiv.org/abs/2412.11283v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.CyclicClassification
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Sign-Switch Lemma and Odd-Dimension Positive-Matrix Stabilizers (`C^d_n`)

Formalization of `lmm:sign switch` (L409–420) and `prop:convex autos odd` (L399–407) from
Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v2`, Le Matematiche 80(1), 2025, 365–385).
(Even-dimension stabilizers `prop:convex autos even`, `cor:ev dim conv pres`, and Zariski
density of `PositiveMatrices` live in `EvenStabilizer.lean`.)

## Main declarations

- `matrix_sign_switch`, `hasConstMinorSign_swap_same_parity`, `minor_sign_of_parity_pres`:
  sign-switch lemma (`lmm:sign switch`) and minor-sign formula for parity-preserving permutations.
- `hasConstMinorSign_of_flips_pos`, `borderedVertexMatrix_permPts_revPerm`,
  `revPerm_mem_posMatStab_iff`: coordinate reflection and index-reversal minor tools.
- `posMatStab_simplex_eq_alternating`, `evenSignProdSubgroup`, `posMatStab_odd_succ_eq`,
  `posMatStabOddSuccEquiv`, `posMatStab_one_eq_bot`, `posMatStab_odd_ge_even`,
  `posMatStabOddGeEvenEquiv`, `posMatStab_odd_ge_odd`, `prop_convex_autos_odd`:
  complete classification of `C^d_n` for odd `d` (`prop:convex autos odd`).

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 397–429 (`lmm:sign switch`,
`prop:convex autos odd`).

## Formalization Notes

None for these results. (See `README.md#formalization-notes` for Sections 3–4 errata.)
-/

public section

namespace Papers.arxiv_2412_11283

open Set

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Sign-switch lemma (`lmm:sign switch`) and parity-respecting minor signs -/
section SignSwitch

private lemma neg_one_pow_add_eq_one_of_mod_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
  rw [← pow_add]; obtain ⟨k, hk⟩ : Even (a + b) := by rw [Nat.even_iff]; omega
  rw [hk]; norm_num

private lemma sign_swap_succAbove {m : ℕ} {i j : Fin (m + 1)} (hne : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin m),
      (⇑(Equiv.swap i j) ∘
          ⇑(OrderEmbedding.ofStrictMono j.succAbove (Fin.strictMono_succAbove j))) =
        ⇑(OrderEmbedding.ofStrictMono i.succAbove (Fin.strictMono_succAbove i)) ∘ ⇑τ ∧
      (Equiv.Perm.sign τ : ℝ) = -((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1) := by
  rcases m with _ | n
  · exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hne
  let ei : Equiv.Perm (Fin (n + 2)) := i.cycleRange⁻¹
  let ej : Equiv.Perm (Fin (n + 2)) := j.cycleRange⁻¹
  have hei0 : ei 0 = i := by simp [ei]
  have hej0 : ej 0 = j := by simp [ej]
  have heis (r : Fin (n + 1)) : ei r.succ = i.succAbove r := by
    simp [ei, Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]
  have hejs (r : Fin (n + 1)) : ej r.succ = j.succAbove r := by
    simp [ej, Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]
  let π : Equiv.Perm (Fin (n + 2)) := ei⁻¹ * Equiv.swap i j * ej
  have hπ0 : π 0 = 0 := by
    change ei⁻¹ (Equiv.swap i j (ej 0)) = 0
    rw [hej0, Equiv.swap_apply_right, ← hei0, Equiv.Perm.inv_def]
    exact ei.symm_apply_apply 0
  let e : Fin (n + 1) ≃ {x : Fin (n + 2) // x ≠ 0} :=
    { toFun := fun r ↦ ⟨r.succ, Fin.succ_ne_zero r⟩, invFun := fun x ↦ x.1.pred x.2,
      left_inv := fun r ↦ Fin.pred_succ r,
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  let τ : Equiv.Perm (Fin (n + 1)) := e.symm.permCongr
    (π.subtypePerm fun x ↦ by nth_rw 1 [← hπ0]; exact π.injective.ne_iff)
  have hτ_succ (r : Fin (n + 1)) : (τ r).succ = π r.succ := by
    simp [τ, Equiv.permCongr_apply, e, Equiv.Perm.subtypePerm_apply]
  have hdecomp : Equiv.Perm.decomposeFin'Symm 0 τ = π := Equiv.Perm.ext fun x ↦ Fin.cases
    (by simp [Equiv.Perm.decomposeFin'Symm_zero, hπ0])
    (fun r ↦ by simp [Equiv.Perm.decomposeFin'Symm_succ, hτ_succ]) x
  refine ⟨τ, funext fun r ↦ ?_, ?_⟩
  · calc Equiv.swap i j (j.succAbove r) = Equiv.swap i j (ej r.succ) := by rw [hejs]
      _ = ei (π r.succ) := by simp [π]
      _ = ei (τ r).succ := by rw [hτ_succ]
      _ = i.succAbove (τ r) := heis (τ r)
  · have hsign : Equiv.Perm.sign π = Equiv.Perm.sign τ := by
      rw [← hdecomp, Equiv.Perm.sign_decomposeFin'Symm]; simp
    rw [← hsign]; simp only [π, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Equiv.Perm.sign_swap hne,
      ei, ej, Fin.sign_cycleRange, Units.val_mul, Units.val_neg, Units.val_one,
      Units.val_pow_eq_pow_val, Int.cast_pow, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring

private lemma orderEmb_eq_succAboveEmb {m : ℕ} (f : Fin m ↪o Fin (m + 1)) :
    ∃ k : Fin (m + 1), k ∉ Set.range f ∧
      f = OrderEmbedding.ofStrictMono k.succAbove (Fin.strictMono_succAbove k) := by
  classical
  have hc : (Finset.univ \ Finset.univ.image f).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have hk_not : k ∉ Set.range f := by
    have hmem : k ∈ Finset.univ \ Finset.univ.image f := hk ▸ Finset.mem_singleton_self k
    simpa [Finset.mem_sdiff, Set.mem_range] using hmem
  let kEmb : Fin m ↪o Fin (m + 1) :=
    OrderEmbedding.ofStrictMono k.succAbove (Fin.strictMono_succAbove k)
  refine ⟨k, hk_not, RelEmbedding.ext fun r ↦ ?_⟩
  have hc_e : (Finset.univ.erase k).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; rfl
  have heq := Finset.orderEmbOfFin_unique' (f := kEmb) hc_e
    fun i ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩
  have heq' := Finset.orderEmbOfFin_unique' (f := f) hc_e
    fun i ↦ Finset.mem_erase.mpr ⟨fun h ↦ hk_not ⟨i, h⟩, Finset.mem_univ _⟩
  exact congrArg (fun g : Fin m ↪o Fin (m + 1) ↦ g r) (heq'.trans heq.symm)

private lemma matrix_det_swap_cols_of_orderEmb {m : ℕ} (X : Matrix (Fin m) (Fin (m + 1)) ℝ)
    {i j : Fin (m + 1)} (hne : i ≠ j) (f : Fin m ↪o Fin (m + 1)) :
    ∃ g : Fin m ↪o Fin (m + 1), (X.submatrix id (⇑(Equiv.swap i j) ∘ f)).det =
      (if (i ∈ Set.range f ∧ j ∈ Set.range f) ∨ i.1 % 2 = j.1 % 2 then -1 else 1) *
        (X.submatrix id g).det := by
  by_cases hi : i ∈ Set.range f <;> by_cases hj : j ∈ Set.range f
  · obtain ⟨a, ha⟩ := hi; obtain ⟨b, hb⟩ := hj
    have hab : a ≠ b := fun h ↦ hne (ha ▸ hb ▸ congrArg f h)
    refine ⟨f, ?_⟩
    have hcomp : X.submatrix id (⇑(Equiv.swap i j) ∘ f) =
        (X.submatrix id f).submatrix id (Equiv.swap a b) := by
      ext r c; simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
      congr 1; rcases eq_or_ne c a with rfl | hac; · simp [ha, hb]
      rcases eq_or_ne c b with rfl | hbc; · simp [ha, hb]
      rw [Equiv.swap_apply_of_ne_of_ne hac hbc, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hac (f.injective (h.trans ha.symm)))
        (fun h ↦ hbc (f.injective (h.trans hb.symm)))]
    rw [hcomp, Matrix.det_permute', Equiv.Perm.sign_swap hab]
    simp [Set.mem_range.mpr ⟨a, ha⟩, Set.mem_range.mpr ⟨b, hb⟩]
  · obtain ⟨k, _, hfe⟩ := orderEmb_eq_succAboveEmb f
    have hkj : k = j := by_contra fun hne' ↦ hj <| by
      rw [hfe]; obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (fun h ↦ hne' h.symm); exact ⟨r, hr⟩
    rw [hkj] at hfe; rw [hfe]; obtain ⟨τ, hcomp, hsign⟩ := sign_swap_succAbove hne
    let iEmb : Fin m ↪o Fin (m + 1) :=
      OrderEmbedding.ofStrictMono i.succAbove (Fin.strictMono_succAbove i)
    refine ⟨iEmb, ?_⟩
    have hmat : X.submatrix id (⇑(Equiv.swap i j) ∘
        ⇑(OrderEmbedding.ofStrictMono j.succAbove (Fin.strictMono_succAbove j))) =
        (X.submatrix id ⇑iEmb).submatrix id τ := by
      ext r c; exact congrArg (X r) (congrFun hcomp c)
    rw [hmat, Matrix.det_permute', hsign]
    have hnotin : j ∉ Set.range (OrderEmbedding.ofStrictMono j.succAbove
        (Fin.strictMono_succAbove j)) := fun ⟨r, hr⟩ ↦ Fin.succAbove_ne j r hr
    simp only [hnotin, and_false, false_or]
    split_ifs with hpar
    · rw [neg_one_pow_add_eq_one_of_mod_eq hpar]
    · have ho : (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1 = -1 := by
        rw [← pow_add]; exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
      rw [ho, neg_neg]
  · obtain ⟨k, _, hfe⟩ := orderEmb_eq_succAboveEmb f
    have hki : k = i := by_contra fun hne' ↦ hi <| by
      rw [hfe]; obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (fun h ↦ hne' h.symm); exact ⟨r, hr⟩
    rw [hki] at hfe; rw [hfe, Equiv.swap_comm]
    obtain ⟨τ, hcomp, hsign⟩ := sign_swap_succAbove hne.symm
    let jEmb : Fin m ↪o Fin (m + 1) :=
      OrderEmbedding.ofStrictMono j.succAbove (Fin.strictMono_succAbove j)
    refine ⟨jEmb, ?_⟩
    have hmat : X.submatrix id (⇑(Equiv.swap j i) ∘
        ⇑(OrderEmbedding.ofStrictMono i.succAbove (Fin.strictMono_succAbove i))) =
        (X.submatrix id ⇑jEmb).submatrix id τ := by
      ext r c; exact congrArg (X r) (congrFun hcomp c)
    rw [hmat, Matrix.det_permute', hsign]
    have hnotin : i ∉ Set.range (OrderEmbedding.ofStrictMono i.succAbove
        (Fin.strictMono_succAbove i)) := fun ⟨r, hr⟩ ↦ Fin.succAbove_ne i r hr
    simp only [hnotin, false_and, false_or]
    split_ifs with hpar
    · rw [mul_comm ((-1 : ℝ) ^ j.1), neg_one_pow_add_eq_one_of_mod_eq hpar]
    · have ho : (-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ i.1 = -1 := by
        rw [← pow_add]; exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
      rw [ho, neg_neg]
  · exfalso; obtain ⟨k, _, hfe⟩ := orderEmb_eq_succAboveEmb f
    have hki : k = i := by_contra fun hne' ↦ hi <| by
      rw [hfe]; obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (fun h ↦ hne' h.symm); exact ⟨r, hr⟩
    rw [hki] at hfe
    exact hj <| by rw [hfe]; obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne.symm; exact ⟨r, hr⟩

/-- **Sign-switch lemma (`lmm:sign switch`, L409–420)**: switching two columns of the same parity
in an `m × (m + 1)` matrix whose maximal minors all have the same strict sign flips the sign of
every maximal minor. -/
theorem matrix_sign_switch {m : ℕ} (X : Matrix (Fin m) (Fin (m + 1)) ℝ)
    (hsame : (∀ f : Fin m ↪o Fin (m + 1), 0 < (X.submatrix id f).det) ∨
      (∀ f : Fin m ↪o Fin (m + 1), (X.submatrix id f).det < 0))
    {i j : Fin (m + 1)} (hne : i ≠ j) (hpar : i.1 % 2 = j.1 % 2) :
    let X' := X.submatrix id ⇑(Equiv.swap i j)
    (∀ f : Fin m ↪o Fin (m + 1), (X.submatrix id f).det > 0 → (X'.submatrix id f).det < 0) ∧
    (∀ f : Fin m ↪o Fin (m + 1), (X.submatrix id f).det < 0 → (X'.submatrix id f).det > 0) := by
  intro X'
  have hflip (f : Fin m ↪o Fin (m + 1)) :
      ∃ g : Fin m ↪o Fin (m + 1), (X'.submatrix id f).det = -(X.submatrix id g).det := by
    obtain ⟨g, hg⟩ := matrix_det_swap_cols_of_orderEmb X hne f
    simp only [hpar, or_true, ↓reduceIte, neg_one_mul] at hg
    exact ⟨g, hg⟩
  refine ⟨fun f _ ↦ ?_, fun f _ ↦ ?_⟩ <;> obtain ⟨g, hg⟩ := hflip f <;> rw [hg]
  · rcases hsame with hpos | hneg
    · exact neg_lt_zero.mpr (hpos g)
    · exfalso; linarith [hneg f]
  · rcases hsame with hpos | hneg
    · exfalso; linarith [hpos f]
    · exact neg_pos.mpr (hneg g)

/-- On `(d + 1) × (d + 2)` configurations with `HasConstMinorSign`, swapping two columns of the
same parity negates the sign of every ordered `(d + 1) × (d + 1)` minor. -/
theorem hasConstMinorSign_swap_same_parity {d : ℕ} {x : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (hx : HasConstMinorSign x) {i j : Fin (d + 2)} (hne : i ≠ j) (hpar : i.1 % 2 = j.1 % 2) :
    (IsPositiveMatrix x → ∀ f : Fin (d + 1) ↪o Fin (d + 2),
      (Affine.Simplex.borderedVertexMatrix (permPts (Equiv.swap i j) x ∘ f)).det < 0) ∧
    ((∀ f : Fin (d + 1) ↪o Fin (d + 2), (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det < 0) →
      IsPositiveMatrix (permPts (Equiv.swap i j) x)) := by
  let X : Matrix (Fin (d + 1)) (Fin (d + 2)) ℝ :=
    Matrix.of fun r c ↦ Fin.cases (1 : ℝ) (fun k ↦ x c k) r
  have hX (f : Fin (d + 1) ↪o Fin (d + 2)) :
      X.submatrix id f = Affine.Simplex.borderedVertexMatrix (x ∘ f) := by
    ext r c; refine Fin.cases (by simp [X]) (fun _ ↦ by simp [X]) r
  have hX' (f : Fin (d + 1) ↪o Fin (d + 2)) :
      (X.submatrix id ⇑(Equiv.swap i j)).submatrix id f =
        Affine.Simplex.borderedVertexMatrix (permPts (Equiv.swap i j) x ∘ f) := by
    ext r c; refine Fin.cases (by simp [X]) (fun k ↦ by
      simp [X, permPts_apply, Equiv.swap_inv]) r
  have hsame : (∀ f : Fin (d + 1) ↪o Fin (d + 2), 0 < (X.submatrix id f).det) ∨
      (∀ f : Fin (d + 1) ↪o Fin (d + 2), (X.submatrix id f).det < 0) :=
    (hasConstMinorSign_iff.mp hx).elim
      (fun hp ↦ Or.inl fun f ↦ by rw [hX]; exact isPositiveMatrix_iff.mp hp f)
      (fun hn ↦ Or.inr fun f ↦ by rw [hX]; exact hn f)
  have hsw := matrix_sign_switch X hsame hne hpar
  refine ⟨fun hp f ↦ by
    rw [← hX']; exact hsw.1 f (by rw [hX]; exact isPositiveMatrix_iff.mp hp f),
    fun hn ↦ isPositiveMatrix_iff.mpr fun f ↦ by rw [← hX']; exact hsw.2 f (by rw [hX]; exact hn f)⟩

/-- Any parity-preserving permutation on `Fin (d + 2)` scales every `(d + 1)`-minor of a
`HasConstMinorSign` configuration by its sign `±1`. -/
theorem minor_sign_of_parity_pres {d : ℕ} {σ : Equiv.Perm (Fin (d + 2))}
    (hσ : ∀ i : Fin (d + 2), (σ i).1 % 2 = i.1 % 2) :
    ∀ x : Fin (d + 2) → EuclideanSpace ℝ (Fin d), HasConstMinorSign x →
      (∀ f : Fin (d + 1) ↪o Fin (d + 2),
        ((Equiv.Perm.sign σ : ℝ) = 1 → 0 <
          (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det →
          0 < (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det) ∧
        ((Equiv.Perm.sign σ : ℝ) = -1 → 0 <
          (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det →
          (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det < 0) ∧
        ((Equiv.Perm.sign σ : ℝ) = 1 →
          (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det < 0 →
          (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det < 0) ∧
        ((Equiv.Perm.sign σ : ℝ) = -1 →
          (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det < 0 →
          0 < (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det)) := by
  have hind : ∀ (k : ℕ) (σ : Equiv.Perm (Fin (d + 2))),
      (∀ i : Fin (d + 2), (σ i).1 % 2 = i.1 % 2) → σ.support.card ≤ k →
      ∀ x : Fin (d + 2) → Pt d, HasConstMinorSign x →
        ∀ f : Fin (d + 1) ↪o Fin (d + 2),
          (0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det →
            0 < (Equiv.Perm.sign σ : ℝ) *
              (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det) ∧
          ((Affine.Simplex.borderedVertexMatrix (x ∘ f)).det < 0 →
            (Equiv.Perm.sign σ : ℝ) *
              (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det < 0) := by
    intro k; induction k using Nat.strong_induction_on with | _ k ih =>
    intro σ hpar hsupp x hx f
    by_cases h1 : σ = 1
    · subst h1; simp [permPts_one]
    · obtain ⟨a, ha⟩ : ∃ a : Fin (d + 2), σ a ≠ a := by
        by_contra hnone; push Not at hnone; exact h1 (Equiv.Perm.ext hnone)
      let sw := Equiv.swap a (σ a); let τ := sw * σ
      have hτpar (i : Fin (d + 2)) : (τ i).1 % 2 = i.1 % 2 := by
        rcases eq_or_ne (σ i) a with hia | hia
        · rw [Equiv.Perm.mul_apply, hia, Equiv.swap_apply_left, hpar a, ← hia, hpar i]
        · rcases eq_or_ne (σ i) (σ a) with his | his
          · rw [Equiv.Perm.mul_apply, his, Equiv.swap_apply_right, σ.injective his]
          · simp [τ, sw, Equiv.swap_apply_of_ne_of_ne hia his, hpar i]
      have hτ_supp : τ.support.card < σ.support.card := by
        have hsub : τ.support ⊂ σ.support := Finset.ssubset_iff_of_subset (fun i hi ↦ by
          simp only [Equiv.Perm.mem_support] at hi ⊢
          intro hsi; apply hi
          have hia : i ≠ a := fun h ↦ ha (h ▸ hsi)
          have his : i ≠ σ a := fun h ↦ ha (σ.injective (h ▸ hsi))
          simp [τ, sw, hsi, Equiv.swap_apply_of_ne_of_ne hia his]) |>.mpr ⟨a,
          Equiv.Perm.mem_support.mpr ha, by simp [τ, sw]⟩
        exact Finset.card_lt_card hsub
      have hτ_ih : ∀ g : Fin (d + 1) ↪o Fin (d + 2),
          (0 < (Affine.Simplex.borderedVertexMatrix (x ∘ g)).det →
            0 < (Equiv.Perm.sign τ : ℝ) *
              (Affine.Simplex.borderedVertexMatrix (permPts τ x ∘ g)).det) ∧
          ((Affine.Simplex.borderedVertexMatrix (x ∘ g)).det < 0 →
            (Equiv.Perm.sign τ : ℝ) *
              (Affine.Simplex.borderedVertexMatrix (permPts τ x ∘ g)).det < 0) :=
        fun g ↦ ih τ.support.card (lt_of_lt_of_le hτ_supp hsupp) τ hτpar le_rfl x hx g
      have hsign_τ : (Equiv.Perm.sign τ : ℝ) = 1 ∨ (Equiv.Perm.sign τ : ℝ) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      have hx_τ : HasConstMinorSign (permPts τ x) := by
        rw [hasConstMinorSign_iff]
        rcases hasConstMinorSign_iff.mp hx with hp | hn <;> rcases hsign_τ with ht | ht
        · exact Or.inl (isPositiveMatrix_iff.mpr fun g ↦ by
            have := (hτ_ih g).1 (isPositiveMatrix_iff.mp hp g)
            rw [ht, one_mul] at this; exact this)
        · exact Or.inr fun g ↦ by
            have := (hτ_ih g).1 (isPositiveMatrix_iff.mp hp g); rw [ht] at this; linarith
        · exact Or.inr fun g ↦ by
            have := (hτ_ih g).2 (hn g); rw [ht, one_mul] at this; exact this
        · exact Or.inl (isPositiveMatrix_iff.mpr fun g ↦ by
            have := (hτ_ih g).2 (hn g); rw [ht] at this; linarith)
      have hsw_par : a.1 % 2 = (σ a).1 % 2 := (hpar a).symm
      have hsw_flip := hasConstMinorSign_swap_same_parity hx_τ ha.symm hsw_par
      have hs : sw * τ = σ := by simp [τ, ← mul_assoc, sw]
      have hperm : permPts σ x = permPts sw (permPts τ x) := by rw [← hs, permPts_mul]
      have hsign : (Equiv.Perm.sign σ : ℝ) = -(Equiv.Perm.sign τ : ℝ) := by
        rw [← hs, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ha.symm]; push_cast; ring
      rw [hperm, hsign]; constructor <;> intro hf
      · rcases hasConstMinorSign_iff.mp hx_τ with hp | hn
        · have h1 := (hτ_ih f).1 hf; rcases hsign_τ with ht | ht
          · exact (by simpa [ht] using neg_pos.mpr (hsw_flip.1 hp f))
          · exfalso; rw [ht] at h1; linarith [isPositiveMatrix_iff.mp hp f]
        · have h1 := (hτ_ih f).1 hf; rcases hsign_τ with ht | ht
          · exfalso; rw [ht, one_mul] at h1; linarith [hn f]
          · exact (by simpa [ht] using isPositiveMatrix_iff.mp (hsw_flip.2 hn) f)
      · rcases hasConstMinorSign_iff.mp hx_τ with hp | hn
        · have h1 := (hτ_ih f).2 hf; rcases hsign_τ with ht | ht
          · exfalso; rw [ht, one_mul] at h1; linarith [isPositiveMatrix_iff.mp hp f]
          · exact (by simpa [ht] using hsw_flip.1 hp f)
        · have h1 := (hτ_ih f).2 hf; rcases hsign_τ with ht | ht
          · exact (by simpa [ht] using neg_lt_zero.mpr (isPositiveMatrix_iff.mp (hsw_flip.2 hn) f))
          · exfalso; rw [ht] at h1; linarith [hn f]
  intro x hx f
  obtain ⟨hpos, hneg⟩ := hind σ.support.card σ hσ le_rfl x hx f
  refine ⟨fun hs hf ↦ ?_, fun hs hf ↦ ?_, fun hs hf ↦ ?_, fun hs hf ↦ ?_⟩
  · have := hpos hf; rw [hs, one_mul] at this; exact this
  · have := hpos hf; rw [hs] at this; linarith
  · have := hneg hf; rw [hs, one_mul] at this; exact this
  · have := hneg hf; rw [hs] at this; linarith

end SignSwitch

/-! ### 2. Odd-dimension stabilizers (`prop:convex autos odd`) -/
section OddStabilizer

private def reflectCoordZero {d n : ℕ} (x : Fin n → Pt d) : Fin n → Pt d :=
  fun c ↦ WithLp.toLp 2 fun i ↦ if i.1 = 0 then -(x c i) else x c i

private lemma reflectCoordZero_det {d : ℕ} (hd : 1 ≤ d) (y : Fin (d + 1) → Pt d) :
    (Affine.Simplex.borderedVertexMatrix (reflectCoordZero y)).det =
      -(Affine.Simplex.borderedVertexMatrix y).det := by
  let i0 : Fin (d + 1) := (⟨0, hd⟩ : Fin d).succ
  have hrow : Affine.Simplex.borderedVertexMatrix (reflectCoordZero y) =
      (Affine.Simplex.borderedVertexMatrix y).updateRow i0
        ((-1 : ℝ) • Affine.Simplex.borderedVertexMatrix y i0) := by
    ext r c; rcases eq_or_ne r i0 with rfl | hne
    · rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
        Affine.Simplex.borderedVertexMatrix_succ_apply,
        Affine.Simplex.borderedVertexMatrix_succ_apply, neg_one_mul]
      simp [reflectCoordZero]
    · rw [Matrix.updateRow_ne hne]; cases r using Fin.cases with
      | zero => simp [Affine.Simplex.borderedVertexMatrix_zero_apply]
      | succ i =>
        have hi : i.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simp [i0, h]))
        simp [Affine.Simplex.borderedVertexMatrix_succ_apply, reflectCoordZero, hi]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

/-- If `σ` maps every `IsPositiveMatrix` configuration to an all-negative-minor configuration
(`1 ≤ d`), then `σ` preserves `HasConstMinorSign`. -/
theorem hasConstMinorSign_of_flips_pos {d n : ℕ} (hd : 1 ≤ d)
    {σ : Equiv.Perm (Fin n)}
    (hflip : ∀ x : Fin n → EuclideanSpace ℝ (Fin d), IsPositiveMatrix x →
      ∀ f : Fin (d + 1) ↪o Fin n,
        (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det < 0) :
    ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      HasConstMinorSign x → HasConstMinorSign (permPts σ x) := by
  intro x hx
  rcases hasConstMinorSign_iff.mp hx with hp | hn
  · exact hasConstMinorSign_iff.mpr (Or.inr (hflip x hp))
  · have hrp : IsPositiveMatrix (reflectCoordZero x) := isPositiveMatrix_iff.mpr fun f ↦ by
      rw [show reflectCoordZero x ∘ f = reflectCoordZero (x ∘ f) from funext fun _ ↦ rfl,
        reflectCoordZero_det hd]; exact neg_pos.mpr (hn f)
    refine hasConstMinorSign_iff.mpr (Or.inl (isPositiveMatrix_iff.mpr fun f ↦ ?_))
    have hneg := hflip (reflectCoordZero x) hrp f
    rw [show permPts σ (reflectCoordZero x) ∘ f = reflectCoordZero (permPts σ x ∘ f) from
        funext fun i ↦ by ext j; simp [permPts_apply, reflectCoordZero],
      reflectCoordZero_det hd] at hneg
    exact neg_lt_zero.mp hneg

/-- Reversing the point order `Fin.revPerm` scales every `(d + 1)`-minor by
`(-1) ^ (d + 1).choose 2`. -/
theorem borderedVertexMatrix_permPts_revPerm {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin (d + 1) ↪o Fin n) :
    ∃ g : Fin (d + 1) ↪o Fin n,
      (Affine.Simplex.borderedVertexMatrix (permPts Fin.revPerm x ∘ f)).det =
        (-1 : ℝ) ^ ((d + 1).choose 2) *
          (Affine.Simplex.borderedVertexMatrix (x ∘ g)).det := by
  classical
  let S : Finset (Fin n) := (Finset.univ.image f).image Fin.revPerm
  have hSc : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ Fin.revPerm.injective,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  let g : Fin (d + 1) ↪o Fin n := S.orderEmbOfFin hSc
  have hsm : StrictMono fun i : Fin (d + 1) ↦ (f (Fin.revPerm i)).rev := fun a b hab ↦
    Fin.rev_lt_rev.mpr (f.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hab))
  let g' : Fin (d + 1) ↪o Fin n := OrderEmbedding.ofStrictMono _ hsm
  have hg' : g' = g := by
    refine RelEmbedding.ext fun r ↦ congrArg (fun h : Fin (d + 1) ↪o Fin n ↦ h r)
      ((Finset.orderEmbOfFin_unique' (f := g') hSc fun i ↦ ?_).trans
        (Finset.orderEmbOfFin_unique' (f := g) hSc fun i ↦ S.orderEmbOfFin_mem hSc i).symm)
    exact Finset.mem_image.mpr ⟨f i.rev, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  have hcomp : permPts Fin.revPerm x ∘ f =
      (x ∘ g) ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin (d + 1))) := by
    funext i; simp only [Function.comp_apply, permPts_apply]
    rw [← hg']; change x (f i).rev = x (f i.rev.rev).rev; simp
  refine ⟨g, ?_⟩
  rw [hcomp, show Affine.Simplex.borderedVertexMatrix ((x ∘ g) ∘ ⇑(Fin.revPerm)) =
      (Affine.Simplex.borderedVertexMatrix (x ∘ g)).submatrix id
        ⇑(Fin.revPerm : Equiv.Perm (Fin (d + 1))) from by
    ext r c; exact Fin.cases (by simp) (fun _ ↦ by
      simp [Affine.Simplex.borderedVertexMatrix_succ_apply]) r,
    Matrix.det_permute', Fin.sign_revPerm]
  simp

private lemma neg_one_pow_succ_choose_two_odd {d : ℕ} (hd : Odd d) :
    (-1 : ℝ) ^ ((d + 1).choose 2) = if Even ((d + 1) / 2) then 1 else -1 := by
  obtain ⟨k, rfl⟩ := hd
  have hch : (2 * k + 1 + 1).choose 2 = (k + 1) * (2 * k + 1) := by
    rw [Nat.choose_two_right, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
      Nat.mul_div_right _ two_pos]
  rw [hch, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  by_cases hk : Even (k + 1)
  · simp only [hk, ↓reduceIte]; exact (hk.mul_right (2 * k + 1)).neg_one_pow
  · simp only [hk, ↓reduceIte]
    exact ((Nat.not_even_iff_odd.mp hk).mul (⟨k, by omega⟩ : Odd (2 * k + 1))).neg_one_pow

/-- Sign formula `(-1) ^ (d + 1).choose 2 = ±1` for even `d`. -/
theorem neg_one_pow_succ_choose_two_even {d : ℕ} (hd : Even d) :
    (-1 : ℝ) ^ ((d + 1).choose 2) = if Even (d / 2) then 1 else -1 := by
  obtain ⟨k, rfl⟩ := hd
  have hch : (k + k + 1).choose 2 = k * (2 * k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel,
      show (k + k + 1) * (k + k) = 2 * (k * (2 * k + 1)) by ring,
      Nat.mul_div_right _ two_pos]
  rw [hch, show (k + k) / 2 = k by omega]
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]; exact (hk.mul_right (2 * k + 1)).neg_one_pow
  · simp only [hk, ↓reduceIte]
    exact ((Nat.not_even_iff_odd.mp hk).mul (⟨k, by omega⟩ : Odd (2 * k + 1))).neg_one_pow

/-- `Fin.revPerm ∈ posMatStab d n` (for `d + 1 ≤ n`) iff `(-1) ^ (d + 1).choose 2 = 1`. -/
theorem revPerm_mem_posMatStab_iff {d n : ℕ} (hdn : d + 1 ≤ n) :
    (Fin.revPerm : Equiv.Perm (Fin n)) ∈ posMatStab d n ↔
      (-1 : ℝ) ^ ((d + 1).choose 2) = 1 := by
  rw [mem_posMatStab_iff]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ isPositiveMatrix_iff.mpr fun f ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
    rw [mem_positiveMatrices_iff] at hx₀
    let f0 : Fin (d + 1) ↪o Fin n := OrderEmbedding.ofStrictMono (Fin.castLE hdn) fun _ _ h ↦ h
    obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x₀ f0
    have h1 := isPositiveMatrix_iff.mp (h x₀ hx₀) f0
    have h2 := isPositiveMatrix_iff.mp hx₀ g
    rw [hg] at h1
    rcases (Nat.even_or_odd ((d + 1).choose 2)).imp (Even.neg_one_pow (α := ℝ))
        (Odd.neg_one_pow (α := ℝ)) with
      he | ho <;> [exact he; exact absurd h1 (by rw [ho, neg_one_mul]; linarith)]
  · obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x f
    rw [hg, h, one_mul]; exact isPositiveMatrix_iff.mp hx g

/-- For every `d : ℕ`, `posMatStab d (d + 1) = alternatingGroup (Fin (d + 1))`. -/
theorem posMatStab_simplex_eq_alternating (d : ℕ) :
    posMatStab d (d + 1) = alternatingGroup (Fin (d + 1)) := by
  ext σ; rw [mem_posMatStab_iff, Equiv.Perm.mem_alternatingGroup]
  let f0 : Fin (d + 1) ↪o Fin (d + 1) := OrderEmbedding.ofStrictMono id fun _ _ h ↦ h
  have hf0 (r : Fin (d + 1)) : f0 r = r := rfl
  have hdet (x : Fin (d + 1) → Pt d) :
      (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f0)).det =
        (Equiv.Perm.sign σ : ℝ) * (Affine.Simplex.borderedVertexMatrix (x ∘ f0)).det := by
    have hcomp : Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f0) =
        (Affine.Simplex.borderedVertexMatrix (x ∘ f0)).submatrix id ⇑σ⁻¹ := by
      ext r c; exact Fin.cases (by simp) (fun i ↦ by
        simp only [Matrix.submatrix_apply, id_eq, Affine.Simplex.borderedVertexMatrix_succ_apply,
          Function.comp_apply, permPts_apply, hf0]) r
    rw [hcomp, Matrix.det_permute', Equiv.Perm.sign_inv]
  have hf_uniq (f : Fin (d + 1) ↪o Fin (d + 1)) : f = f0 :=
    RelEmbedding.ext fun r ↦ congrArg (fun h : Fin (d + 1) ↪o Fin (d + 1) ↦ h r)
      ((Finset.orderEmbOfFin_unique' (f := f) (by simp) fun i ↦ Finset.mem_univ _).trans
        (Finset.orderEmbOfFin_unique' (f := f0) (by simp) fun i ↦ Finset.mem_univ _).symm)
  rcases eq_or_ne d 0 with rfl | hd0
  · have hσ : σ = 1 := Equiv.Perm.ext fun i ↦ (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
    subst hσ; simp [isPositiveMatrix_iff, permPts_one]
  · refine ⟨fun h ↦ ?_, fun hs x hx ↦ isPositiveMatrix_iff.mpr fun f ↦ ?_⟩
    · obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 1)
      rw [mem_positiveMatrices_iff] at hx₀
      have hp := isPositiveMatrix_iff.mp (h x₀ hx₀) f0
      have hp₀ := isPositiveMatrix_iff.mp hx₀ f0
      rw [hdet] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with heq | heq
      · exact heq
      · exfalso; rw [heq] at hp; simp only [Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_one_mul] at hp; linarith
    · rw [hf_uniq f, hdet, hs]; simpa using isPositiveMatrix_iff.mp hx f0

/-- Subgroup of `Equiv.Perm (Fin a) × Equiv.Perm (Fin b)` with product sign `+1`. -/
def evenSignProdSubgroup (a b : ℕ) : Subgroup (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :=
  MonoidHom.ker
    { toFun := fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ↦
        Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }

/-- Membership characterization for `evenSignProdSubgroup a b`. -/
@[simp] theorem mem_evenSignProdSubgroup_iff {a b : ℕ}
    (p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) :
    p ∈ evenSignProdSubgroup a b ↔ Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = 1 := Iff.rfl

/-- For odd `d`,
`posMatStab d (d + 2) = alternatingGroup (Fin (d + 2)) ⊓ cyclicPolytopeAut d (d + 2)`. -/
theorem posMatStab_odd_succ_eq {d : ℕ} (hd : Odd d) :
    posMatStab d (d + 2) = alternatingGroup (Fin (d + 2)) ⊓ cyclicPolytopeAut d (d + 2) := by
  ext σ; simp only [Subgroup.mem_inf, Equiv.Perm.mem_alternatingGroup]
  refine ⟨fun hσ ↦ ?_, fun ⟨hs, hc⟩ ↦ ?_⟩
  · have hc := posMatStab_le_cyclicPolytopeAut d (d + 2) hσ
    have hpar := (mem_cyclicPolytopeAut_odd_succ_iff hd).mp hc
    obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d (d + 2)
    rw [mem_positiveMatrices_iff] at hx₀
    let f0 : Fin (d + 1) ↪o Fin (d + 2) := OrderEmbedding.ofStrictMono Fin.castSucc fun _ _ h ↦ h
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · exact ⟨hs, hc⟩
    · exfalso
      have hneg := (minor_sign_of_parity_pres hpar x₀
          (hasConstMinorSign_iff.mpr (Or.inl hx₀)) f0).2.1
        (by simp [hs]) (isPositiveMatrix_iff.mp hx₀ f0)
      linarith [isPositiveMatrix_iff.mp ((mem_posMatStab_iff.mp hσ) x₀ hx₀) f0]
  · have hpar := (mem_cyclicPolytopeAut_odd_succ_iff hd).mp hc
    exact mem_posMatStab_iff.mpr fun x hx ↦ isPositiveMatrix_iff.mpr fun f ↦
      (minor_sign_of_parity_pres hpar x (hasConstMinorSign_iff.mpr (Or.inl hx)) f).1
        (by simp [hs]) (isPositiveMatrix_iff.mp hx f)

/-- For odd `d`, `posMatStab d (d + 2) ≃* evenSignProdSubgroup ((d + 3) / 2) ((d + 2) / 2)`. -/
def posMatStabOddSuccEquiv {d : ℕ} (hd : Odd d) :
    posMatStab d (d + 2) ≃* evenSignProdSubgroup ((d + 3) / 2) ((d + 2) / 2) := by
  let g0 := cyclicPolytopeAutOddSuccEquiv hd
  refine
    { toFun := fun σ ↦ ⟨g0 ⟨σ.1, posMatStab_le_cyclicPolytopeAut d (d + 2) σ.2⟩, by
        have hmem : σ.1 ∈ alternatingGroup (Fin (d + 2)) ⊓ cyclicPolytopeAut d (d + 2) :=
          (posMatStab_odd_succ_eq hd).le σ.2
        have h1 : Equiv.Perm.sign σ.1 = 1 :=
          Equiv.Perm.mem_alternatingGroup.mp (Subgroup.mem_inf.mp hmem).1
        rw [mem_evenSignProdSubgroup_iff]; dsimp only [g0]
        rw [← sign_cyclicPolytopeAutOddSuccEquiv hd
          ⟨σ.1, posMatStab_le_cyclicPolytopeAut d (d + 2) σ.2⟩, h1]⟩
      invFun := fun p ↦ ⟨(g0.symm p.1).1, by
        rw [posMatStab_odd_succ_eq hd, Subgroup.mem_inf, Equiv.Perm.mem_alternatingGroup]
        refine ⟨?_, (g0.symm p.1).2⟩
        rw [sign_cyclicPolytopeAutOddSuccEquiv hd (g0.symm p.1), g0.apply_symm_apply]
        exact (mem_evenSignProdSubgroup_iff p.1).mp p.2⟩
      left_inv := fun σ ↦ Subtype.ext (by
        change ((g0.symm (g0 ⟨σ.1, _⟩)).1) = σ.1; simp [g0.symm_apply_apply])
      right_inv := fun p ↦ Subtype.ext (by
        change g0 ⟨(g0.symm p.1).1, _⟩ = p.1; simp [g0.apply_symm_apply])
      map_mul' := fun σ τ ↦ Subtype.ext (by
        change g0 ⟨σ.1 * τ.1, _⟩ = g0 ⟨σ.1, _⟩ * g0 ⟨τ.1, _⟩
        rw [← map_mul]; rfl) }

/-- For `d = 1` and all `n : ℕ`, `posMatStab 1 n = ⊥`. -/
theorem posMatStab_one_eq_bot (n : ℕ) : posMatStab 1 n = ⊥ := by
  rw [eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_bot]
  have hst {y : Fin n → Pt 1} (hy : IsPositiveMatrix y) :
      StrictMono (fun i : Fin n ↦ y i ⟨0, Nat.one_pos⟩) := fun i j hij ↦ by
    let f : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono ![i, j]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    have hp := isPositiveMatrix_iff.mp hy f
    rw [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub, Matrix.det_unique] at hp
    exact sub_pos.mp hp
  obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices 1 n
  rw [mem_positiveMatrices_iff] at hx₀
  have hσinv : StrictMono (⇑σ⁻¹) := fun i j hij ↦ (hst hx₀).lt_iff_lt.mp <| by
    simpa [permPts_apply] using hst (mem_posMatStab_iff.mp hσ x₀ hx₀) hij
  have hσm : StrictMono (⇑σ) := fun i j hij ↦ by_contra fun hle ↦
    (lt_or_eq_of_le (not_lt.mp hle)).elim (fun hlt ↦ not_lt_of_gt hij (by simpa using hσinv hlt))
      (fun heq ↦ hij.ne (σ.injective heq.symm))
  exact Equiv.Perm.ext fun i ↦ le_antisymm (by simpa using hσinv.id_le (σ i)) (hσm.id_le i)

private lemma swap_zero_last_det_split {d n : ℕ} (hd2 : 2 ≤ d) (hd : Odd d) (hdn : d + 3 ≤ n)
    {x : Fin n → Pt d} (hx : IsPositiveMatrix x) :
    let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    let f0 : Fin (d + 1) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1, by omega⟩) fun _ _ h ↦ h
    let f1 : Fin (d + 1) ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1 + 1, by omega⟩) fun _ _ h ↦ by
        simp only [Fin.lt_def] at h ⊢; omega
    (Affine.Simplex.borderedVertexMatrix (permPts sw x ∘ f0)).det < 0 ∧
      0 < (Affine.Simplex.borderedVertexMatrix (permPts sw x ∘ f1)).det := by
  intro sw f0 f1
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  have hf1_val (r : Fin (d + 1)) : (f1 r).1 = r.1 + 1 := rfl
  have hf0_val (r : Fin (d + 1)) : (f0 r).1 = r.1 := rfl
  have hsw1 (r : Fin (d + 1)) : permPts sw x (f1 r) = x (f1 r) := by
    have hlt := r.isLt
    rw [permPts_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by rw [hf1_val]; dsimp [z0]; omega))
      (Fin.ne_of_val_ne (by rw [hf1_val]; dsimp [zn]; omega))]
  have hf1_eq : permPts sw x ∘ f1 = x ∘ f1 := funext hsw1
  let g0 : Fin (d + 1) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun r ↦ if r.1 < d then ⟨r.1 + 1, by omega⟩ else zn) fun a b hab ↦ by
    have : a.1 < b.1 := hab; dsimp; split_ifs <;> exact Fin.lt_def.mpr (by dsimp [zn]; omega)
  have hg0_last : g0 (Fin.last d) = zn := by
    change (if (Fin.last d).1 < d then _ else zn) = zn; simp
  have hg0_cast (j : Fin d) : g0 j.castSucc = ⟨j.1 + 1, by omega⟩ := by
    change (if j.castSucc.1 < d then _ else zn) = _; simp [j.isLt]
  have hrot : (permPts sw x ∘ f0) = (x ∘ g0) ∘ ⇑((finRotate (d + 1))⁻¹) := funext fun r ↦ by
    rw [Function.comp_apply, permPts_apply, Equiv.swap_inv]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · rw [show f0 0 = z0 from rfl, Equiv.swap_apply_left]
      have hinv0 : (finRotate (d + 1))⁻¹ 0 = Fin.last d :=
        (finRotate (d + 1)).symm_apply_eq.mpr finRotate_last.symm
      dsimp only [Function.comp_apply]; rw [hinv0, hg0_last]
    · have hj1 : (f0 j.succ).1 = j.1 + 1 := hf0_val j.succ
      have hne0 : f0 j.succ ≠ z0 := Fin.ne_of_val_ne (by rw [hj1]; dsimp [z0]; omega)
      have hnen : f0 j.succ ≠ zn := Fin.ne_of_val_ne (by
        rw [hj1]; have := j.isLt; dsimp [zn]; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hnen]
      have hrot_inv : (finRotate (d + 1))⁻¹ j.succ = j.castSucc :=
        (finRotate (d + 1)).symm_apply_eq.mpr (by simp)
      dsimp only [Function.comp_apply]; rw [hrot_inv, hg0_cast j]
      exact congrArg x (Fin.ext hj1)
  have hmat0 : Affine.Simplex.borderedVertexMatrix (permPts sw x ∘ f0) =
      (Affine.Simplex.borderedVertexMatrix (x ∘ g0)).submatrix id
        ⇑((finRotate (d + 1))⁻¹) := by
    ext r c; refine Fin.cases (by simp) (fun _ ↦ by
      simp [Affine.Simplex.borderedVertexMatrix_succ_apply, hrot]) r
  refine ⟨?_, hf1_eq ▸ isPositiveMatrix_iff.mp hx f1⟩
  rw [hmat0, Matrix.det_permute', Equiv.Perm.sign_inv, sign_finRotate, Nat.add_sub_cancel]
  push_cast; rw [hd.neg_one_pow, neg_one_mul]
  exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hx g0)

/-- For odd `d` and `n ≥ d + 3`, if `(d + 1) / 2` is even,
`posMatStab d n = Subgroup.zpowers Fin.revPerm`. -/
theorem posMatStab_odd_ge_even {d n : ℕ} (hd : Odd d) (hdn : d + 3 ≤ n)
    (hdiv : Even ((d + 1) / 2)) :
    posMatStab d n = Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin n)) := by
  have hd2 : 2 ≤ d := by
    by_contra hlt; have : d = 1 := by obtain ⟨k, rfl⟩ := hd; omega
    subst this; exact Nat.not_even_iff_odd.mpr (by decide) hdiv
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap z0 zn
  have hrev_in : (Fin.revPerm : Equiv.Perm (Fin n)) ∈ posMatStab d n := by
    rw [revPerm_mem_posMatStab_iff (by omega), neg_one_pow_succ_choose_two_odd hd]; simp [hdiv]
  have hsw_not : sw ∉ posMatStab d n := fun hmem ↦ by
    obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
    rw [mem_positiveMatrices_iff] at hx₀
    have hsplit := swap_zero_last_det_split hd2 hd hdn hx₀
    have hp := isPositiveMatrix_iff.mp (mem_posMatStab_iff.mp hmem x₀ hx₀)
      (OrderEmbedding.ofStrictMono (fun r : Fin (d + 1) ↦ ⟨r.1, by omega⟩) fun _ _ h ↦ h)
    linarith [hsplit.1]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hrev_in)
  intro σ hσ
  have hc := (mem_cyclicPolytopeAut_odd_ge_iff hd2 hd hdn σ).mp
    (posMatStab_le_cyclicPolytopeAut d n hσ)
  rcases hc with rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact absurd hσ hsw_not
  · exact Subgroup.mem_zpowers _
  · exfalso
    have hmul : sw * Fin.revPerm * Fin.revPerm ∈ posMatStab d n :=
      (posMatStab d n).mul_mem hσ hrev_in
    rw [mul_assoc, show (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 from
      Equiv.Perm.ext Fin.rev_rev, mul_one] at hmul
    exact hsw_not hmul

/-- Isomorphism `posMatStab d n ≃* Multiplicative (ZMod 2)` for odd `d`, `n ≥ d + 3`,
`Even ((d + 1) / 2)`. -/
noncomputable def posMatStabOddGeEvenEquiv {d n : ℕ} (hd : Odd d) (hdn : d + 3 ≤ n)
    (hdiv : Even ((d + 1) / 2)) : posMatStab d n ≃* Multiplicative (ZMod 2) := by
  have hne : (Fin.revPerm : Equiv.Perm (Fin n)) ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p ⟨0, by omega⟩).1) h
    simp [Fin.val_rev] at h0; omega
  have hord : orderOf (Fin.revPerm : Equiv.Perm (Fin n)) = 2 :=
    orderOf_eq_prime (by rw [pow_two]; exact Equiv.Perm.ext Fin.rev_rev) hne
  let φ : Multiplicative (ZMod 2) →* posMatStab d n :=
    { toFun := fun x ↦ if x = 1 then 1 else ⟨Fin.revPerm, posMatStab_odd_ge_even hd hdn hdiv ▸
        Subgroup.mem_zpowers _⟩
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases Multiplicative.eq_one_or_eq_ofAdd_one x with rfl | rfl <;>
          rcases Multiplicative.eq_one_or_eq_ofAdd_one y with rfl | rfl
        · simp
        · simp
        · simp
        · have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
          have hne' : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
          simp only [h2, ↓reduceIte, hne']
          exact Subtype.ext (Equiv.Perm.ext Fin.rev_rev).symm }
  refine (MulEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun σ ↦ ?_⟩).symm
  · have hne' : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases Multiplicative.eq_one_or_eq_ofAdd_one x with rfl | rfl <;>
      rcases Multiplicative.eq_one_or_eq_ofAdd_one y with rfl | rfl
    · rfl
    · have hxy' := congrArg (fun z : posMatStab d n ↦ z.1) hxy
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, hne',
        OneMemClass.coe_one] at hxy'
      exact absurd hxy'.symm hne
    · have hxy' := congrArg (fun z : posMatStab d n ↦ z.1) hxy
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, hne', ↓reduceIte,
        OneMemClass.coe_one] at hxy'
      exact absurd hxy' hne
    · rfl
  · have hmem : σ.1 ∈ Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin n)) :=
      posMatStab_odd_ge_even hd hdn hdiv ▸ σ.2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hz : (Fin.revPerm : Equiv.Perm (Fin n)) ^ k = 1 ∨
        (Fin.revPerm : Equiv.Perm (Fin n)) ^ k = Fin.revPerm := by
      have hpow : (Fin.revPerm : Equiv.Perm (Fin n)) ^ k =
          (Fin.revPerm : Equiv.Perm (Fin n)) ^ (k % 2) := by
        rw [← zpow_mod_orderOf, hord]; norm_cast
      rw [hpow]; have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h0 | h1
      · left; simp [h0]
      · right; simp [h1]
    rcases hz with h1 | h2
    · exact ⟨1, Subtype.ext (by simpa [φ, hk] using h1.symm)⟩
    · exact ⟨Multiplicative.ofAdd 1, Subtype.ext (by
        simp [φ, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide, ← hk, h2])⟩

/-- For odd `d`, `n ≥ d + 3`, and odd `(d + 1) / 2`, `posMatStab d n = ⊥`. -/
theorem posMatStab_odd_ge_odd {d n : ℕ} (hd : Odd d) (hdn : d + 3 ≤ n)
    (hdiv : Odd ((d + 1) / 2)) : posMatStab d n = ⊥ := by
  have hdnz : d ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hd) Even.zero
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hdnz)) with rfl | hd2
  · exact posMatStab_one_eq_bot n
  · have hd2' : 2 ≤ d := hd2
    let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
    let sw : Equiv.Perm (Fin n) := Equiv.swap z0 zn
    have hrev_not : (Fin.revPerm : Equiv.Perm (Fin n)) ∉ posMatStab d n := by
      rw [revPerm_mem_posMatStab_iff (by omega), neg_one_pow_succ_choose_two_odd hd]
      simp [hdiv]; norm_num
    have hsw_not : sw ∉ posMatStab d n := fun hmem ↦ by
      obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
      rw [mem_positiveMatrices_iff] at hx₀
      linarith [(swap_zero_last_det_split hd2' hd hdn hx₀).1,
        isPositiveMatrix_iff.mp (mem_posMatStab_iff.mp hmem x₀ hx₀)
          (OrderEmbedding.ofStrictMono (fun r : Fin (d + 1) ↦ ⟨r.1, by omega⟩) fun _ _ h ↦ h)]
    have hsr_not : sw * Fin.revPerm ∉ posMatStab d n := fun hmem ↦ by
      obtain ⟨x₀, hx₀⟩ := nonempty_positiveMatrices d n
      rw [mem_positiveMatrices_iff] at hx₀
      let f1 : Fin (d + 1) ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1 + 1, by omega⟩) fun _ _ h ↦ by
          simp only [Fin.lt_def] at h ⊢; omega
      have hneg_rev : ∀ f : Fin (d + 1) ↪o Fin n,
          (Affine.Simplex.borderedVertexMatrix (permPts Fin.revPerm x₀ ∘ f)).det < 0 := fun f ↦ by
        obtain ⟨g, hg⟩ := borderedVertexMatrix_permPts_revPerm x₀ f
        rw [hg, neg_one_pow_succ_choose_two_odd hd,
          show (if Even ((d + 1) / 2) then (1 : ℝ) else -1) = -1 by
            simp [Nat.not_even_iff_odd.mpr hdiv], neg_one_mul]
        exact neg_lt_zero.mpr (isPositiveMatrix_iff.mp hx₀ g)
      have hp_rev : IsPositiveMatrix (reflectCoordZero (permPts Fin.revPerm x₀)) :=
        isPositiveMatrix_iff.mpr fun f ↦ by
          rw [show reflectCoordZero (permPts Fin.revPerm x₀) ∘ f =
              reflectCoordZero (permPts Fin.revPerm x₀ ∘ f) from funext fun _ ↦ rfl,
            reflectCoordZero_det (by omega)]
          exact neg_pos.mpr (hneg_rev f)
      have hpos1 := (swap_zero_last_det_split hd2' hd hdn hp_rev).2
      rw [show permPts sw (reflectCoordZero (permPts Fin.revPerm x₀)) ∘ f1 =
          reflectCoordZero (permPts (sw * Fin.revPerm) x₀ ∘ f1) from funext fun r ↦ by
        ext i; simp [permPts_mul, permPts_apply, reflectCoordZero],
        reflectCoordZero_det (by omega)] at hpos1
      linarith [isPositiveMatrix_iff.mp (mem_posMatStab_iff.mp hmem x₀ hx₀) f1]
    rw [eq_bot_iff]; intro σ hσ; rw [Subgroup.mem_bot]
    have hc := (mem_cyclicPolytopeAut_odd_ge_iff hd2' hd hdn σ).mp
      (posMatStab_le_cyclicPolytopeAut d n hσ)
    rcases hc with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hσ hsw_not
    · exact absurd hσ hrev_not
    · exact absurd hσ hsr_not

/-- **Classification of `C^d_n` for odd `d` (`prop:convex autos odd`, L399–407)**. -/
theorem prop_convex_autos_odd {d n : ℕ} (hd : Odd d) :
    (n = d + 1 → posMatStab d n = alternatingGroup (Fin n)) ∧
    (n = d + 2 → Nonempty (posMatStab d n ≃*
      evenSignProdSubgroup ((n + 1) / 2) (n / 2))) ∧
    (d + 3 ≤ n → Even ((d + 1) / 2) → Nonempty (posMatStab d n ≃* Multiplicative (ZMod 2))) ∧
    (d + 3 ≤ n → Odd ((d + 1) / 2) → posMatStab d n = ⊥) :=
  ⟨by rintro rfl; exact posMatStab_simplex_eq_alternating d,
   by rintro rfl; refine ⟨?_⟩
      simpa only [show d + 2 + 1 = d + 3 by omega] using posMatStabOddSuccEquiv hd,
   fun hdn hdiv ↦ ⟨posMatStabOddGeEvenEquiv hd hdn hdiv⟩,
   fun hdn hdiv ↦ posMatStab_odd_ge_odd hd hdn hdiv⟩

end OddStabilizer

end Papers.arxiv_2412_11283
