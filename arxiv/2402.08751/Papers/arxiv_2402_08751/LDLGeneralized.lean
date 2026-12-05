module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic
import Papers.arxiv_2402_08751.LDL
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4 (Part 2): Generalized Linear Decision Lists (Theorem 5, Corollary 5.1, Conjecture 1)

This module formalizes:
- `theorem_ldl_generalized` (Theorem 5 / `th:ldl_generalized`): Arbitrary Linear Decision Lists
  of depth `m ≤ n` admit NN representations of size `≤ m + 1` and resolution
  `O((m + 1) (RES(diag(W Wᵀ)) + 1))` (which dominates `O(RES(W⁺) + m RES(diag(W Wᵀ)))`),
  proved unconditionally via row-by-row full-rank integer perturbation and exact Gram-matrix
  Hadamard/adjugate bounds.
- `corollary_sym_ldl` (Corollary 5.1 / `cor:sym_ldl`): Every symmetric Boolean function `f`
  satisfies `NN(f) ≤ I(f)`.
- `ldlComplexity`, `ldlNNConjecture` (Conjecture 1: `NN(f) ≤ LDL(f) + 1`), and the partial
  theorem `nnComplexity_le_ldlComplexity_add_one` for `LDL(f) ≤ n`.
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset Matrix

/-! ### Part 1: Full-rank integer perturbation and Gram-matrix Hadamard/adjugate bounds -/

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hs hprod_nn (le_trans hfa hga)

/-- Row-by-row integer perturbation: given `m ≤ n` integer rows `W`, produces `m` linearly
independent rows `W̃` over `ℚ` where each row is either `4 W_i` or `4 W_i + e_j`. -/
private lemma exists_fullRank_perturbation {m n : ℕ} (hmn : m ≤ n) (W : Matrix (Fin m) (Fin n) ℤ) :
    ∃ W' : Matrix (Fin m) (Fin n) ℤ,
      LinearIndependent ℚ (fun i : Fin m => fun r : Fin n => (W' i r : ℚ)) ∧
      ∀ i : Fin m, (∀ r : Fin n, W' i r = 4 * W i r) ∨
        ∃ j : Fin n, ∀ r : Fin n, W' i r = 4 * W i r + if r = j then 1 else 0 := by
  classical
  have hrec : ∀ k : ℕ, (hk : k ≤ m) →
      ∃ rows : Fin k → Fin n → ℤ,
        LinearIndependent ℚ (fun i : Fin k => fun r : Fin n => (rows i r : ℚ)) ∧
        ∀ i : Fin k, (∀ r : Fin n, rows i r = 4 * W ⟨i.val, by omega⟩ r) ∨
          ∃ j : Fin n, ∀ r : Fin n,
            rows i r = 4 * W ⟨i.val, by omega⟩ r + if r = j then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
      exact linearIndependent_empty_type
    | succ k ih =>
      intro hk
      obtain ⟨rows, hli, hform⟩ := ih (by omega)
      let rowQ : Fin k → Fin n → ℚ := fun i r => (rows i r : ℚ)
      let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range rowQ)
      let base : Fin n → ℤ := fun r => 4 * W ⟨k, by omega⟩ r
      let baseQ : Fin n → ℚ := fun r => (base r : ℚ)
      have hpick : ∃ newRow : Fin n → ℤ,
          (fun r : Fin n => (newRow r : ℚ)) ∉ V ∧
          ((∀ r : Fin n, newRow r = 4 * W ⟨k, by omega⟩ r) ∨
            ∃ j : Fin n, ∀ r : Fin n,
              newRow r = 4 * W ⟨k, by omega⟩ r + if r = j then 1 else 0) := by
        by_cases hmem : baseQ ∈ V
        · have hV_ne_top : V ≠ ⊤ := by
            intro htop
            have hrank_le : Module.finrank ℚ V ≤ k := by
              have h1 : Module.finrank ℚ V = Fintype.card (Fin k) := by
                have hspan : ⊤ ≤ Submodule.span ℚ (Set.range fun i : Fin k =>
                    (⟨rowQ i, Submodule.subset_span ⟨i, rfl⟩⟩ : V)) := by
                  intro x _
                  have hx : (x : Fin n → ℚ) ∈ V := x.2
                  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
                  obtain ⟨c, hc⟩ := hx
                  refine ⟨c, Subtype.ext ?_⟩
                  simpa using hc
                have hliV : LinearIndependent ℚ (fun i : Fin k =>
                    (⟨rowQ i, Submodule.subset_span ⟨i, rfl⟩⟩ : V)) := by
                  rw [linearIndependent_iff'] at hli ⊢
                  intro s g hg i hi
                  have hval : ∑ j ∈ s, g j • rowQ j = 0 := by
                    have := congrArg Subtype.val hg
                    simpa using this
                  exact hli s g hval i hi
                exact Module.finrank_eq_card_basis (Module.Basis.mk hliV hspan)
              simpa using le_of_eq h1
            have htop_rank : Module.finrank ℚ V = n := by
              rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
            omega
          have hex_j : ∃ j : Fin n, Pi.single (M := fun _ : Fin n => ℚ) j (1 : ℚ) ∉ V := by
            by_contra hall
            push Not at hall
            apply hV_ne_top
            rw [eq_top_iff]
            intro v _
            have hv : v = ∑ j : Fin n, v j • Pi.single (M := fun _ : Fin n => ℚ) j (1 : ℚ) := by
              funext r; simp [Finset.sum_apply, Pi.single_apply]
            rw [hv]
            exact Submodule.sum_mem V fun j _ => Submodule.smul_mem V (v j) (hall j)
          obtain ⟨j, hj⟩ := hex_j
          refine ⟨fun r => base r + if r = j then 1 else 0, ?_, Or.inr ⟨j, fun _ => rfl⟩⟩
          intro hmem'
          apply hj
          have hsub : Pi.single (M := fun _ : Fin n => ℚ) j (1 : ℚ) =
              (fun r : Fin n => ((base r + if r = j then 1 else 0 : ℤ) : ℚ)) - baseQ := by
            funext r
            by_cases hr : r = j
            · subst hr; simp [baseQ]
            · simp [hr, baseQ]
          rw [hsub]
          exact V.sub_mem hmem' hmem
        · exact ⟨base, hmem, Or.inl (fun _ => rfl)⟩
      obtain ⟨newRow, hnew_not_mem, hnew_form⟩ := hpick
      let rows' : Fin (k + 1) → Fin n → ℤ := Fin.snoc rows newRow
      refine ⟨rows', ?_, ?_⟩
      · rw [linearIndependent_iff']
        intro s g hg i hi
        have hlast_zero : (if Fin.last k ∈ s then g (Fin.last k) else 0) = 0 := by
          by_contra hne
          have hmem_last : Fin.last k ∈ s := by
            by_contra hnot; simp [hnot] at hne
          have hg_ne : g (Fin.last k) ≠ 0 := by simpa [hmem_last] using hne
          apply hnew_not_mem
          let s' : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ s
          have hsum_eq : g (Fin.last k) • (fun r => (newRow r : ℚ)) +
              ∑ j ∈ s', g j.castSucc • rowQ j = 0 := by
            have hsplit : ∑ x ∈ s, g x • (fun r => (rows' x r : ℚ)) =
                g (Fin.last k) • (fun r => (newRow r : ℚ)) +
                  ∑ j ∈ s', g j.castSucc • rowQ j := by
              rw [← Finset.add_sum_erase s _ hmem_last]
              congr 1
              · simp [rows', Fin.snoc_last]
              · refine Finset.sum_bij (fun x hx => ⟨x.val, by
                    have hne_l : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                    have : x.val ≠ k := fun h => hne_l (Fin.ext h)
                    omega⟩)
                  (fun x hx => by
                    have hmem_s := (Finset.mem_erase.mp hx).2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    have hne_l : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                    have hcs : (⟨x.val, by
                        have : x.val ≠ k := fun h => hne_l (Fin.ext h)
                        omega⟩ : Fin k).castSucc = x := Fin.ext rfl
                    rw [hcs]; exact hmem_s)
                  (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                  (fun j hj => ⟨j.castSucc, Finset.mem_erase.mpr
                    ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
                  (fun x hx => by
                    have hne_l : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                    have hlt : x.val < k := by
                      have : x.val ≠ k := fun h => hne_l (Fin.ext h); omega
                    have hcs : (⟨x.val, hlt⟩ : Fin k).castSucc = x := Fin.ext rfl
                    have hsnoc : rows' x = rows ⟨x.val, hlt⟩ := by
                      have h1 : rows' (⟨x.val, hlt⟩ : Fin k).castSucc = rows ⟨x.val, hlt⟩ := by
                        simp only [rows', Fin.snoc_castSucc]
                      rwa [hcs] at h1
                    simp only [rowQ, hcs, hsnoc])
            rw [← hsplit]; exact hg
          have hnew_eq : (fun r => (newRow r : ℚ)) =
              (-(g (Fin.last k))⁻¹) • ∑ j ∈ s', g j.castSucc • rowQ j := by
            have h1 : g (Fin.last k) • (fun r => (newRow r : ℚ)) =
                -(∑ j ∈ s', g j.castSucc • rowQ j) := eq_neg_of_add_eq_zero_left hsum_eq
            have h2 := congrArg (fun v => (g (Fin.last k))⁻¹ • v) h1
            simp only [inv_smul_smul₀ hg_ne, smul_neg] at h2
            simpa [neg_smul] using h2
          rw [hnew_eq]
          exact V.smul_mem _ (V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
        have hli_k := linearIndependent_iff'.mp hli
        let s' : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ s
        have hsum_k : ∑ j ∈ s', g j.castSucc • rowQ j = 0 := by
          have hsplit : ∑ x ∈ s, g x • (fun r => (rows' x r : ℚ)) =
              (if Fin.last k ∈ s then g (Fin.last k) else 0) • (fun r => (newRow r : ℚ)) +
                ∑ j ∈ s', g j.castSucc • rowQ j := by
            by_cases hmem_last : Fin.last k ∈ s
            · simp only [hmem_last, ↓reduceIte]
              rw [← Finset.add_sum_erase s _ hmem_last]
              congr 1
              · simp [rows', Fin.snoc_last]
              · refine Finset.sum_bij (fun x hx => ⟨x.val, by
                    have hne_l : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                    have : x.val ≠ k := fun h => hne_l (Fin.ext h)
                    omega⟩)
                  (fun x hx => by
                    have hne_l : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                    have hcs : (⟨x.val, by
                        have : x.val ≠ k := fun h => hne_l (Fin.ext h)
                        omega⟩ : Fin k).castSucc = x := Fin.ext rfl
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [hcs]; exact (Finset.mem_erase.mp hx).2)
                  (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                  (fun j hj => ⟨j.castSucc, Finset.mem_erase.mpr
                    ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
                  (fun x hx => by
                    have hne_l : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                    have hlt : x.val < k := by
                      have : x.val ≠ k := fun h => hne_l (Fin.ext h); omega
                    have hcs : (⟨x.val, hlt⟩ : Fin k).castSucc = x := Fin.ext rfl
                    have hsnoc : rows' x = rows ⟨x.val, hlt⟩ := by
                      have h1 : rows' (⟨x.val, hlt⟩ : Fin k).castSucc = rows ⟨x.val, hlt⟩ := by
                        simp only [rows', Fin.snoc_castSucc]
                      rwa [hcs] at h1
                    simp only [rowQ, hcs, hsnoc])
            · simp only [hmem_last, ↓reduceIte, zero_smul, zero_add]
              refine Finset.sum_bij (fun x hx => ⟨x.val, by
                  have hne_l : x ≠ Fin.last k := fun h => hmem_last (h ▸ hx)
                  have : x.val ≠ k := fun h => hne_l (Fin.ext h)
                  omega⟩)
                (fun x hx => by
                  have hne_l : x ≠ Fin.last k := fun h => hmem_last (h ▸ hx)
                  have hcs : (⟨x.val, by
                      have : x.val ≠ k := fun h => hne_l (Fin.ext h)
                      omega⟩ : Fin k).castSucc = x := Fin.ext rfl
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [hcs]; exact hx)
                (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                (fun j hj => ⟨j.castSucc, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
                (fun x hx => by
                  have hne_l : x ≠ Fin.last k := fun h => hmem_last (h ▸ hx)
                  have hlt : x.val < k := by
                    have : x.val ≠ k := fun h => hne_l (Fin.ext h); omega
                  have hcs : (⟨x.val, hlt⟩ : Fin k).castSucc = x := Fin.ext rfl
                  have hsnoc : rows' x = rows ⟨x.val, hlt⟩ := by
                    have h1 : rows' (⟨x.val, hlt⟩ : Fin k).castSucc = rows ⟨x.val, hlt⟩ := by
                      simp only [rows', Fin.snoc_castSucc]
                    rwa [hcs] at h1
                  simp only [rowQ, hcs, hsnoc])
          rw [hsplit, hlast_zero, zero_smul, zero_add] at hg
          exact hg
        refine Fin.lastCases ?_ (fun j hj => ?_) i hi
        · intro hmem_last; simpa [hmem_last] using hlast_zero
        · exact hli_k s' (fun j => g j.castSucc) hsum_k j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [rows', Fin.snoc_last] using hnew_form
        · simpa [rows', Fin.snoc_castSucc] using hform j
  obtain ⟨rows, hli, hform⟩ := hrec m (le_refl m)
  exact ⟨rows, hli, hform⟩

/-- Symmetric positive definite matrix over `ℚ`. -/
private def IsPosDefQ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ v : Fin k → ℚ, v ≠ 0 → 0 < ∑ i : Fin k, ∑ j : Fin k, v i * A i j * v j

private lemma spd_diag_pos {k : ℕ} {A : Matrix (Fin k) (Fin k) ℚ} (hA : IsPosDefQ A) (i : Fin k) :
    0 < A i i := by
  let v : Fin k → ℚ := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h0; have := congrFun h0 i; simp [v] at this
  have hpos := hA.2 v hv
  have hval : (∑ p : Fin k, ∑ q : Fin k, v p * A p q * v q) = A i i := by
    rw [Finset.sum_eq_single i
      (fun p _ hp => Finset.sum_eq_zero fun q _ => by simp [v, Pi.single_eq_of_ne hp])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single i
      (fun q _ hq => by simp [v, Pi.single_eq_of_ne hq])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [v]
  linarith

private lemma spd_two_by_two {k : ℕ} {A : Matrix (Fin k) (Fin k) ℚ} (hA : IsPosDefQ A)
    (i j : Fin k) : (A i j) ^ 2 ≤ A i i * A j j := by
  by_cases hij : i = j
  · subst hij; rw [sq]
  · have hjj : 0 < A j j := spd_diag_pos hA j
    let t : ℚ := -(A i j / A j j)
    let v : Fin k → ℚ := fun r => if r = i then 1 else if r = j then t else 0
    have hnn : 0 ≤ ∑ p : Fin k, ∑ q : Fin k, v p * A p q * v q := by
      by_cases hv : v = 0
      · simp [hv]
      · exact le_of_lt (hA.2 v hv)
    have hquad : (∑ p : Fin k, ∑ q : Fin k, v p * A p q * v q) =
        A i i + 2 * t * A i j + t ^ 2 * A j j := by
      have hinner : ∀ p : Fin k, (∑ q : Fin k, v p * A p q * v q) =
          v p * A p i + v p * A p j * t := by
        intro p
        have hsum : (∑ q : Fin k, v p * A p q * v q) =
            ∑ q ∈ ({i, j} : Finset (Fin k)), v p * A p q * v q := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          simp [v, hq.1, hq.2]
        rw [hsum, Finset.sum_pair hij]
        simp [v, Ne.symm hij]
      simp_rw [hinner]
      have houter : (∑ p : Fin k, (v p * A p i + v p * A p j * t)) =
          ∑ p ∈ ({i, j} : Finset (Fin k)), (v p * A p i + v p * A p j * t) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [v, hp.1, hp.2]
      rw [houter, Finset.sum_pair hij]
      simp only [v, ↓reduceIte, Ne.symm hij, one_mul]
      rw [hA.1 j i]; ring
    rw [hquad] at hnn
    have hjj_ne : A j j ≠ 0 := ne_of_gt hjj
    have hcalc : A i i + 2 * t * A i j + t ^ 2 * A j j =
        (A i i * A j j - (A i j) ^ 2) / A j j := by
      dsimp only [t]; field_simp [hjj_ne]; ring
    rw [hcalc, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma spd_submatrix {l k : ℕ} {A : Matrix (Fin k) (Fin k) ℚ} (hA : IsPosDefQ A)
    (f : Fin l → Fin k) (hf : Function.Injective f) :
    IsPosDefQ (A.submatrix f f) := by
  classical
  refine ⟨fun i j => hA.1 (f i) (f j), fun w hw => ?_⟩
  let v : Fin k → ℚ := fun r =>
    if h : ∃ i : Fin l, f i = r then w (Classical.choose h) else 0
  have hv_f : ∀ i : Fin l, v (f i) = w i := by
    intro i
    have hex : ∃ j : Fin l, f j = f i := ⟨i, rfl⟩
    simp only [v, hex, ↓reduceDIte]
    rw [hf (Classical.choose_spec hex)]
  have hv_ne : v ≠ 0 := by
    intro h0; apply hw; funext i
    rw [← hv_f i]; exact congrFun h0 (f i)
  have hpos := hA.2 v hv_ne
  have heq : (∑ p : Fin k, ∑ q : Fin k, v p * A p q * v q) =
      ∑ i : Fin l, ∑ j : Fin l, w i * A (f i) (f j) * w j := by
    have hinner : ∀ p : Fin k, (∑ q : Fin k, v p * A p q * v q) =
        ∑ j : Fin l, v p * A p (f j) * w j := by
      intro p
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun q _ hq => ?_)]
      · rw [Finset.sum_image (fun a _ b _ h => hf h)]
        exact Finset.sum_congr rfl fun j _ => by rw [hv_f j]
      · have hnot : ¬ ∃ j : Fin l, f j = q := by
          intro ⟨j, hj⟩; exact hq (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp [v, hnot]
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun p _ hp => ?_)]
    · rw [Finset.sum_image (fun a _ b _ h => hf h)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv_f i]
    · have hnot : ¬ ∃ i : Fin l, f i = p := by
        intro ⟨i, hi⟩; exact hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      exact Finset.sum_eq_zero fun j _ => by simp [v, hnot]
  simpa [Matrix.submatrix_apply, heq] using hpos

private lemma spd_schur_isPosDef {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ}
    (hA : IsPosDefQ A) :
    let d := A 0 0
    let S : Matrix (Fin k) (Fin k) ℚ := fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / d
    IsPosDefQ S := by
  intro d S
  have hd : 0 < d := spd_diag_pos hA 0
  have hd_ne : d ≠ 0 := ne_of_gt hd
  refine ⟨fun i j => by
      simp only [S]; rw [hA.1 i.succ j.succ, hA.1 i.succ 0, hA.1 0 j.succ]; ring,
    fun w hw => ?_⟩
  let α : ℚ := -(∑ i : Fin k, A 0 i.succ * w i) / d
  let v : Fin (k + 1) → ℚ := Fin.cons α w
  have hv_ne : v ≠ 0 := by
    intro h0; apply hw; funext i
    have := congrFun h0 i.succ; simpa [v] using this
  have hpos := hA.2 v hv_ne
  have hcalc : (∑ p : Fin (k + 1), ∑ q : Fin (k + 1), v p * A p q * v q) =
      ∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j := by
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    set B : ℚ := ∑ i : Fin k, A 0 i.succ * w i
    have h1 : (∑ j : Fin k, α * A 0 j.succ * w j) = α * B := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i : Fin k, (w i * A i.succ 0 * α + ∑ j : Fin k, w i * A i.succ j.succ * w j)) =
        α * B + ∑ i : Fin k, ∑ j : Fin k, w i * A i.succ j.succ * w j := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hA.1 i.succ 0]; ring
    have h3 : (∑ i : Fin k, ∑ j : Fin k, w i * S i j * w j) =
        (∑ i : Fin k, ∑ j : Fin k, w i * A i.succ j.succ * w j) - B ^ 2 / d := by
      have hterm : ∀ i j : Fin k, w i * S i j * w j =
          w i * A i.succ j.succ * w j - (A 0 i.succ * w i) * (A 0 j.succ * w j) / d := by
        intro i j; simp only [S]; rw [hA.1 i.succ 0]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      have hprod : (∑ i : Fin k, ∑ j : Fin k, (A 0 i.succ * w i) * (A 0 j.succ * w j) / d) =
          B ^ 2 / d := by
        simp_rw [← Finset.sum_div]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      exact hprod
    rw [h1, h2, h3]
    have hα : α * d * α + α * B + α * B = -(B ^ 2 / d) := by
      dsimp only [α]; field_simp [hd_ne]; ring
    change α * d * α + α * B +
      (α * B + ∑ i : Fin k, ∑ j : Fin k, w i * A i.succ j.succ * w j) = _
    linarith
  linarith

private lemma spd_det_eq_mul_schur {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ}
    (hA : IsPosDefQ A) :
    let d := A 0 0
    let S : Matrix (Fin k) (Fin k) ℚ := fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / d
    A.det = d * S.det := by
  intro d S
  have hd : 0 < d := spd_diag_pos hA 0
  have hd_ne : d ≠ 0 := ne_of_gt hd
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := fun p q =>
    if p = q then 1 else if q = 0 then -(A p 0 / d) else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro p q hpq
    have hlt : p < q := hpq
    have hne : p ≠ q := ne_of_lt hlt
    have hq0 : q ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le p) hlt)
    simp [L, hne, hq0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun p _ => by simp [L]
  have hLA_col0 : ∀ p : Fin (k + 1), (L * A) p 0 = if p = 0 then d else 0 := by
    intro p
    rw [Matrix.mul_apply]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 0
        (fun r _ hr => by simp [L, hr, Ne.symm hr]) (fun h => absurd (Finset.mem_univ 0) h)]
      simp [L, d]
    · simp only [hp0, ↓reduceIte]
      have hsub : (∑ r : Fin (k + 1), L p r * A r 0) =
          ∑ r ∈ ({0, p} : Finset (Fin (k + 1))), L p r * A r 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [L, Ne.symm hr.2, hr.1]
      rw [hsub, Finset.sum_pair (Ne.symm hp0)]
      simp only [L, hp0, ↓reduceIte]
      change -(A p 0 / d) * d + 1 * A p 0 = 0
      field_simp [hd_ne]; ring
  have hLA_sub : (L * A).submatrix Fin.succ Fin.succ = S := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, S]
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hsub : (∑ r : Fin (k + 1), L i.succ r * A r j.succ) =
        ∑ r ∈ ({0, i.succ} : Finset (Fin (k + 1))), L i.succ r * A r j.succ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [L, Ne.symm hr.2, hr.1]
    rw [hsub, Finset.sum_pair (Ne.symm hi0)]
    simp only [L, hi0, ↓reduceIte]
    ring
  have hdet_LA : (L * A).det = d * S.det := by
    rw [Matrix.det_succ_column_zero (L * A)]
    rw [Finset.sum_eq_single 0
      (fun p _ hp => by rw [hLA_col0 p]; simp [hp])
      (fun h => absurd (Finset.mem_univ 0) h)]
    rw [hLA_col0 0]
    simp only [↓reduceIte]
    have hsub0 : (L * A).submatrix (Fin.succAbove 0) Fin.succ = S := by
      simpa [Fin.succAbove_zero] using hLA_sub
    rw [hsub0]; simp
  rw [Matrix.det_mul, hL_det, one_mul] at hdet_LA
  exact hdet_LA

private lemma spd_det_pos_and_hadamard {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) (hA : IsPosDefQ A) :
    0 < A.det ∧ A.det ≤ ∏ i : Fin k, A i i := by
  induction k with
  | zero => simp
  | succ k ih =>
    let d := A 0 0
    let S : Matrix (Fin k) (Fin k) ℚ := fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / d
    have hd : 0 < d := spd_diag_pos hA 0
    have hS_spd : IsPosDefQ S := spd_schur_isPosDef hA
    obtain ⟨hS_pos, hS_had⟩ := ih S hS_spd
    have hdet : A.det = d * S.det := spd_det_eq_mul_schur hA
    refine ⟨by rw [hdet]; exact mul_pos hd hS_pos, ?_⟩
    rw [hdet, Fin.prod_univ_succ]
    have hS_le : ∀ i : Fin k, S i i ≤ A i.succ i.succ := by
      intro i
      simp only [S]
      rw [hA.1 i.succ 0]
      have : 0 ≤ A 0 i.succ * A 0 i.succ / d := div_nonneg (mul_self_nonneg _) (le_of_lt hd)
      linarith
    have hprod_le : ∏ i : Fin k, S i i ≤ ∏ i : Fin k, A i.succ i.succ :=
      finset_prod_le_prod Finset.univ (fun i => S i i) (fun i => A i.succ i.succ)
        (fun i _ => le_of_lt (spd_diag_pos hS_spd i)) (fun i _ => hS_le i)
    exact mul_le_mul_of_nonneg_left (le_trans hS_had hprod_le) (le_of_lt hd)

private lemma spd_adjugate_abs_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) (hA : IsPosDefQ A)
    (M : ℚ) (hM_nn : 0 ≤ M) (hdiag : ∀ i : Fin k, A i i ≤ M) (i j : Fin k) :
    |A.adjugate i j| ≤ M ^ (k - 1) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨hdet_pos, _⟩ := spd_det_pos_and_hadamard A hA
    have hdet_ne : A.det ≠ 0 := ne_of_gt hdet_pos
    have hadj_spd : IsPosDefQ A.adjugate := by
      refine ⟨fun p q => ?_, fun v hv => ?_⟩
      · have hsym : Aᵀ = A := by ext a b; exact hA.1 b a
        have ht : A.adjugateᵀ = A.adjugate := by rw [Matrix.adjugate_transpose, hsym]
        exact congrFun (congrFun ht q) p
      · let u : Fin (k + 1) → ℚ := A.adjugate.mulVec v
        have hAu : A.mulVec u = A.det • v := by
          dsimp only [u]
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hu_ne : u ≠ 0 := by
          intro h0
          rw [h0, Matrix.mulVec_zero] at hAu
          apply hv
          funext r
          have hr := congrFun hAu r
          simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hr
          exact (mul_eq_zero.mp hr.symm).resolve_left hdet_ne
        have hu_pos := hA.2 u hu_ne
        have hquad : A.det *
              (∑ p : Fin (k + 1), ∑ q : Fin (k + 1), v p * A.adjugate p q * v q) =
            ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), u p * A p q * u q := by
          have hlhs : (∑ p : Fin (k + 1), ∑ q : Fin (k + 1), v p * A.adjugate p q * v q) =
              ∑ p : Fin (k + 1), v p * u p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [u, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          have hrhs : (∑ p : Fin (k + 1), ∑ q : Fin (k + 1), u p * A p q * u q) =
              ∑ p : Fin (k + 1), u p * (A.mulVec u p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [hlhs, hrhs, hAu, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        nlinarith
    have hadj_diag : ∀ p : Fin (k + 1), A.adjugate p p ≤ M ^ k := by
      intro p
      have heq : A.adjugate p p = (A.submatrix p.succAbove p.succAbove).det := by
        rw [Matrix.adjugate_apply, Matrix.det_succ_row _ p]
        rw [Finset.sum_eq_single p
          (fun q _ hq => by
            simp [Matrix.updateRow_self, Pi.single_eq_of_ne hq])
          (fun h => absurd (Finset.mem_univ p) h)]
        have hsub : (A.updateRow p (Pi.single p (1 : ℚ))).submatrix p.succAbove p.succAbove =
            A.submatrix p.succAbove p.succAbove := by
          ext a b
          simp [Matrix.submatrix_apply]
        rw [hsub]
        simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, ← two_mul, pow_mul]
        norm_num
      rw [heq]
      have hsub_spd : IsPosDefQ (A.submatrix p.succAbove p.succAbove) :=
        spd_submatrix hA p.succAbove p.succAbove_right_injective
      obtain ⟨_, hhad⟩ := spd_det_pos_and_hadamard _ hsub_spd
      calc
        (A.submatrix p.succAbove p.succAbove).det
          ≤ ∏ r : Fin k, A (p.succAbove r) (p.succAbove r) := hhad
        _ ≤ ∏ _r : Fin k, M :=
          finset_prod_le_prod Finset.univ (fun r => A (p.succAbove r) (p.succAbove r))
            (fun _ => M) (fun r _ => le_of_lt (spd_diag_pos hA _)) (fun r _ => hdiag _)
        _ = M ^ k := by simp
    have hcs := spd_two_by_two hadj_spd i j
    have hsq_le : (A.adjugate i j) ^ 2 ≤ (M ^ k) ^ 2 := by
      have hi_pos := spd_diag_pos hadj_spd i
      have hj_pos := spd_diag_pos hadj_spd j
      have hi_le := hadj_diag i
      have hj_le := hadj_diag j
      nlinarith
    have hMk_nn : 0 ≤ M ^ k := pow_nonneg hM_nn k
    rw [show k + 1 - 1 = k by omega, abs_le]
    constructor <;> nlinarith

/-! ### Part 2: Theorem 5 (`th:ldl_generalized`), Corollary 5.1, and Conjecture 1 -/

/-- **Theorem 5 (`th:ldl_generalized`)**: Any `n`-input Linear Decision List of depth `m ≤ n`
(with arbitrary integer weights and biases, no regularity conditions) admits a rational NN
representation of size at most `m + 1` and resolution `O((m + 1) (RES(diag(W Wᵀ)) + 1))`. -/
theorem theorem_ldl_generalized {m n : ℕ} (hmn : m ≤ n) (L : LinearDecisionList m n) :
    ∃ r : RationalNNRep L.eval,
      r.size ≤ m + 1 ∧
      r.resolution ≤ 14 * (m + 1) * (vecResolution (diagGram L.weights) + 6) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString n, L.eval x = L.defaultLabel := fun _ => rfl
    refine ⟨(RationalNNRep.const L.defaultLabel).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp [RationalNNRep.size_const]
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let S_row : Fin m → ℤ := fun i => ∑ r : Fin n, (L.weights i r) ^ 2
    have hS_row_nn : ∀ i : Fin m, 0 ≤ S_row i :=
      fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
    let b_c : Fin m → ℤ := fun i => max (-S_row i) (min (L.biases i) (S_row i + 1))
    have hdot_bounds : ∀ (i : Fin m) (x : BitString n),
        -S_row i ≤ dotBit (L.weights i) x ∧ dotBit (L.weights i) x ≤ S_row i := by
      intro i x
      have habs : |dotBit (L.weights i) x| ≤ S_row i := by
        calc
          |dotBit (L.weights i) x|
            ≤ ∑ r : Fin n, |L.weights i r * bitVal (x r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : Fin n, (L.weights i r) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]
            have hb1 : |bitVal (R := ℤ) (x r)| ≤ 1 := by cases x r <;> simp [bitVal_eq]
            have h1 : |L.weights i r| ≤ (L.weights i r) ^ 2 := by
              rcases eq_or_ne (L.weights i r) 0 with h0 | h0
              · simp [h0]
              · have := Int.one_le_abs h0
                have : |L.weights i r| ≤ |L.weights i r| * |L.weights i r| := by nlinarith
                simpa [sq_abs, sq] using this
            nlinarith [abs_nonneg (L.weights i r)]
      exact abs_le.mp habs
    have hclamp_eq : ∀ (i : Fin m) (x : BitString n),
        linearThresholdFn (L.weights i) (b_c i) x =
          linearThresholdFn (L.weights i) (L.biases i) x := by
      intro i x
      simp only [linearThresholdFn_eq]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      obtain ⟨hlo, hhi⟩ := hdot_bounds i x
      dsimp only [b_c]
      constructor <;> intro h <;> omega
    have hbc_abs : ∀ i : Fin m, |b_c i| ≤ S_row i + 1 := by
      intro i
      have hnn := hS_row_nn i
      dsimp only [b_c]
      rw [abs_le]; constructor <;> omega
    obtain ⟨W', hW'_li, hW'_form⟩ := exists_fullRank_perturbation hmn L.weights
    let b' : Fin m → ℤ := fun i => 4 * b_c i - 2
    let S_max : ℕ := Finset.univ.sup (fun i : Fin m => (S_row i).natAbs)
    have hS_row_le_max : ∀ i : Fin m, S_row i ≤ (S_max : ℤ) := by
      intro i
      have hle : (S_row i).natAbs ≤ S_max :=
        Finset.le_sup (f := fun i : Fin m => (S_row i).natAbs) (Finset.mem_univ i)
      have hcast : ((S_row i).natAbs : ℤ) ≤ (S_max : ℤ) := by exact_mod_cast hle
      rwa [Int.natAbs_of_nonneg (hS_row_nn i)] at hcast
    let M : ℕ := 25 * S_max + 3
    have hM_pos : 1 ≤ M := by omega
    have hnorm' : ∀ i : Fin m, ∑ r : Fin n, (W' i r) ^ 2 ≤ (M : ℤ) := by
      intro i
      rcases hW'_form i with h0 | ⟨j, hj⟩
      · have heq : (∑ r : Fin n, (W' i r) ^ 2) = 16 * S_row i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [h0 r]; ring
        rw [heq]; have := hS_row_le_max i; have := hS_row_nn i
        dsimp only [M]; push_cast; linarith
      · have hle_term : ∀ r : Fin n,
            (W' i r) ^ 2 ≤ 16 * (L.weights i r) ^ 2 +
              if r = j then 8 * (L.weights i j) ^ 2 + 1 else 0 := by
          intro r
          rw [hj r]
          by_cases hr : r = j
          · subst hr; simp only [↓reduceIte]
            have h1 : |L.weights i r| ≤ (L.weights i r) ^ 2 := by
              rcases eq_or_ne (L.weights i r) 0 with h0 | h0
              · simp [h0]
              · have := Int.one_le_abs h0
                have : |L.weights i r| ≤ |L.weights i r| * |L.weights i r| := by nlinarith
                simpa [sq_abs, sq] using this
            have h2 := (abs_le.mp h1).2
            nlinarith
          · simp [hr]; ring_nf; exact le_refl _
        have hsum_le : (∑ r : Fin n, (W' i r) ^ 2) ≤ 24 * S_row i + 1 := by
          calc
            ∑ r : Fin n, (W' i r) ^ 2
              ≤ ∑ r : Fin n, (16 * (L.weights i r) ^ 2 +
                  if r = j then 8 * (L.weights i j) ^ 2 + 1 else 0) :=
                Finset.sum_le_sum fun r _ => hle_term r
            _ = 16 * S_row i + (8 * (L.weights i j) ^ 2 + 1) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']; simp [S_row]
            _ ≤ 24 * S_row i + 1 := by
              have hsq : (L.weights i j) ^ 2 ≤ S_row i :=
                Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ j)
              linarith
        have := hS_row_le_max i; have := hS_row_nn i; dsimp only [M]; push_cast; linarith
    have hb_bound' : ∀ i : Fin m, |b' i| ≤ 2 * (M : ℤ) := by
      intro i
      have h1 := hbc_abs i
      have h2 := hS_row_le_max i
      have htri := abs_sub (4 * b_c i) 2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4),
        abs_of_pos (by norm_num : (0 : ℤ) < 2)] at htri
      dsimp only [b', M]; push_cast; linarith
    have hlt_eq_and_margin : ∀ (i : Fin m) (x : BitString n),
        (linearThresholdFn (L.weights i) (b_c i) x = true → 1 ≤ dotBit (W' i) x - b' i) ∧
        (linearThresholdFn (L.weights i) (b_c i) x = false → dotBit (W' i) x - b' i ≤ -1) := by
      intro i x
      have hdot_rel : dotBit (W' i) x = 4 * dotBit (L.weights i) x ∨
          dotBit (W' i) x = 4 * dotBit (L.weights i) x + 1 := by
        rcases hW'_form i with h0 | ⟨j, hj⟩
        · left
          simp only [dotBit_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [h0 r]; ring
        · have hcalc : dotBit (W' i) x = 4 * dotBit (L.weights i) x + bitVal (x j) := by
            simp only [dotBit_eq]
            have hpt : ∀ r : Fin n, W' i r * bitVal (x r) =
                4 * (L.weights i r * bitVal (x r)) + if r = j then bitVal (x j) else 0 := by
              intro r; rw [hj r]; split_ifs with hr
              · subst hr; ring
              · ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
            simp
          cases hx : x j
          · left; simpa [hx, bitVal_eq] using hcalc
          · right; simpa [hx, bitVal_eq] using hcalc
      constructor
      · intro ht
        have hle : b_c i ≤ dotBit (L.weights i) x := by simpa [linearThresholdFn_eq] using ht
        dsimp only [b']; rcases hdot_rel with h | h <;> omega
      · intro hf
        have hlt : dotBit (L.weights i) x < b_c i := by
          have : ¬ (b_c i ≤ dotBit (L.weights i) x) := by simpa [linearThresholdFn_eq] using hf
          omega
        dsimp only [b']; rcases hdot_rel with h | h <;> omega
    have hmargin' : ∀ i : Fin m, ∀ x : BitString n,
        1 ≤ dotBit (W' i) x - b' i ∨ dotBit (W' i) x - b' i ≤ -1 := by
      intro i x
      cases h : linearThresholdFn (L.weights i) (b_c i) x
      · exact Or.inr ((hlt_eq_and_margin i x).2 h)
      · exact Or.inl ((hlt_eq_and_margin i x).1 h)
    let G_int : Matrix (Fin m) (Fin m) ℤ := fun i j => ∑ r : Fin n, W' i r * W' j r
    let G_q : Matrix (Fin m) (Fin m) ℚ := fun i j => (G_int i j : ℚ)
    have hG_spd : IsPosDefQ G_q := by
      refine ⟨fun i j => by
          simp only [G_q, G_int]
          push_cast; refine Finset.sum_congr rfl fun r _ => mul_comm _ _,
        fun v hv => ?_⟩
      have hquad : (∑ i : Fin m, ∑ j : Fin m, v i * G_q i j * v j) =
          ∑ r : Fin n, (∑ i : Fin m, v i * (W' i r : ℚ)) ^ 2 := by
        symm
        have h1 : ∀ r : Fin n, (∑ i : Fin m, v i * (W' i r : ℚ)) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, v i * ((W' i r : ℚ) * (W' j r : ℚ)) * v j := by
          intro r
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        calc
          ∑ r : Fin n, (∑ i : Fin m, v i * (W' i r : ℚ)) ^ 2
            = ∑ r : Fin n, ∑ i : Fin m, ∑ j : Fin m,
                v i * ((W' i r : ℚ) * (W' j r : ℚ)) * v j :=
              Finset.sum_congr rfl fun r _ => h1 r
          _ = ∑ i : Fin m, ∑ r : Fin n, ∑ j : Fin m,
                v i * ((W' i r : ℚ) * (W' j r : ℚ)) * v j := Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin n,
                v i * ((W' i r : ℚ) * (W' j r : ℚ)) * v j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin m, v i * G_q i j * v j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [G_q, G_int]; push_cast
              rw [Finset.mul_sum, Finset.sum_mul]
      rw [hquad]
      have hvec_ne : (fun r : Fin n => ∑ i : Fin m, v i * (W' i r : ℚ)) ≠ 0 := by
        intro h0
        have hlin : ∑ i : Fin m, v i • (fun r : Fin n => (W' i r : ℚ)) = 0 := by
          funext r; simpa [Finset.sum_apply] using congrFun h0 r
        have hzero := linearIndependent_iff'.mp hW'_li Finset.univ v hlin
        exact hv (funext fun i => hzero i (Finset.mem_univ i))
      have hex_r : ∃ r : Fin n, (∑ i : Fin m, v i * (W' i r : ℚ)) ≠ 0 := by
        by_contra hall; push Not at hall; exact hvec_ne (funext hall)
      obtain ⟨r0, hr0⟩ := hex_r
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hr0)
        (Finset.single_le_sum (f := fun r => (∑ i : Fin m, v i * (W' i r : ℚ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ r0))
    have hG_diag : ∀ i : Fin m, G_q i i ≤ (M : ℚ) := by
      intro i
      have h := hnorm' i
      have hq : (∑ r : Fin n, (W' i r : ℚ) ^ 2) ≤ (M : ℚ) := by exact_mod_cast h
      have heq : G_q i i = ∑ r : Fin n, (W' i r : ℚ) ^ 2 := by
        simp only [G_q, G_int]; push_cast
        refine Finset.sum_congr rfl fun r _ => (sq _).symm
      rw [heq]; exact hq
    obtain ⟨hG_det_pos_q, hG_det_le_q⟩ := spd_det_pos_and_hadamard G_q hG_spd
    have hG_det_eq : G_q.det = (G_int.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) G_int).symm
    have hG_det_pos : 0 < G_int.det := by
      have : (0 : ℚ) < (G_int.det : ℚ) := by rwa [← hG_det_eq]
      exact_mod_cast this
    have hG_det_le : G_int.det ≤ (M : ℤ) ^ m := by
      have hprod : ∏ i : Fin m, G_q i i ≤ (M : ℚ) ^ m := by
        calc
          ∏ i : Fin m, G_q i i ≤ ∏ _i : Fin m, (M : ℚ) :=
            finset_prod_le_prod Finset.univ (fun i => G_q i i) (fun _ => (M : ℚ))
              (fun i _ => le_of_lt (spd_diag_pos hG_spd i)) (fun i _ => hG_diag i)
          _ = (M : ℚ) ^ m := by simp
      have hle : (G_int.det : ℚ) ≤ ((M : ℤ) ^ m : ℚ) := by
        rw [← hG_det_eq]; exact_mod_cast le_trans hG_det_le_q hprod
      exact_mod_cast hle
    have hG_adj_le : ∀ i j : Fin m, |G_int.adjugate i j| ≤ (M : ℤ) ^ (m - 1) := by
      intro i j
      have hq := spd_adjugate_abs_le G_q hG_spd (M : ℚ) (Nat.cast_nonneg M) hG_diag i j
      have hadj_eq : G_q.adjugate i j = (G_int.adjugate i j : ℚ) := by
        have hmap : G_q.adjugate = G_int.adjugate.map (Int.castRingHom ℚ) := by
          have h1 : (G_int.adjugate.map (Int.castRingHom ℚ)) * G_q =
              G_q.det • (1 : Matrix (Fin m) (Fin m) ℚ) := by
            rw [hG_det_eq]
            ext a b
            have h := congrFun (congrFun (Matrix.adjugate_mul G_int) a) b
            rw [Matrix.mul_apply]
            simp only [G_q, Matrix.map_apply, Int.coe_castRingHom,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            rw [show (∑ c : Fin m, (G_int.adjugate a c : ℚ) * (G_int c b : ℚ)) =
                (((G_int.adjugate * G_int) a b : ℤ) : ℚ) by simp [Matrix.mul_apply]]
            rw [h]; by_cases hab : a = b <;> simp [hab]
          have h2 : G_q.adjugate * G_q = G_q.det • (1 : Matrix (Fin m) (Fin m) ℚ) :=
            Matrix.adjugate_mul G_q
          have hdet_ne : G_q.det ≠ 0 := ne_of_gt hG_det_pos_q
          have h3 := congrArg (fun X => X * G_q.adjugate) (h2.trans h1.symm)
          simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h3
          ext a b
          have hab := congrFun (congrFun h3 a) b
          simp only [Matrix.smul_apply, smul_eq_mul] at hab
          exact mul_left_cancel₀ hdet_ne hab
        rw [hmap, Matrix.map_apply, Int.coe_castRingHom]
      rw [hadj_eq] at hq
      exact_mod_cast hq
    let K_nat : ℕ := 8 * M
    have hK_nat_pos : 0 < K_nat := by omega
    have hKq_ne : (K_nat : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hK_nat_pos
    let B_num : Fin m → ℤ := fun i =>
      b' i * (K_nat : ℤ) ^ m +
        ∑ j : Fin m, if j.val < i.val then (K_nat : ℤ) ^ (m - 1 - j.val) * G_int i j else 0
    let B_q : Fin m → ℚ := fun i => (B_num i : ℚ) / (K_nat : ℚ) ^ m
    have hB_eq : ∀ i : Fin m, B_q i = (b' i : ℚ) +
        ∑ j : Fin m, if j.val < i.val then
          (1 / (K_nat : ℚ) ^ (j.val + 1)) * (G_int i j : ℚ) else 0 := by
      intro i
      simp only [B_q, B_num]
      rw [div_eq_iff (pow_ne_zero m hKq_ne), add_mul, Finset.sum_mul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · have hexp : (K_nat : ℚ) ^ m =
            (K_nat : ℚ) ^ (j.val + 1) * (K_nat : ℚ) ^ (m - 1 - j.val) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]; field_simp [hKq_ne]
      · simp
    let y_num : Fin m → ℤ := fun i => ∑ j : Fin m, G_int.adjugate i j * B_num j
    let D_nat : ℕ := G_int.det.natAbs
    have hD_pos : 0 < D_nat := by omega
    have hD_eq : (D_nat : ℤ) = G_int.det := Int.natAbs_of_nonneg (le_of_lt hG_det_pos)
    let den : ℕ := D_nat * K_nat ^ m
    have hden_pos : 0 < den := Nat.mul_pos hD_pos (pow_pos hK_nat_pos m)
    let xStar : Fin n → ℚ := fun r =>
      ((∑ i : Fin m, W' i r * y_num i : ℤ) : ℚ) / (den : ℚ)
    have hfeas' : ∀ i : Fin m,
        ∑ r : Fin n, (W' i r : ℚ) *
          (xStar r - ∑ j : Fin m, if j.val < i.val then
            (1 / ((8 * M : ℕ) : ℚ) ^ (j.val + 1)) * (W' j r : ℚ) else 0) = (b' i : ℚ) := by
      intro i
      have hWx : ∑ r : Fin n, (W' i r : ℚ) * xStar r = B_q i := by
        have hD_q : (D_nat : ℚ) = (G_int.det : ℚ) := by
          calc
            (D_nat : ℚ) = ((D_nat : ℤ) : ℚ) := by simp
            _ = (G_int.det : ℚ) := by rw [hD_eq]
        have hGdet_ne : (G_int.det : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hG_det_pos
        have hden_q : (den : ℚ) = (G_int.det : ℚ) * (K_nat : ℚ) ^ m := by
          simp only [den, Nat.cast_mul, Nat.cast_pow, hD_q]
        have hsum_int : ∑ r : Fin n, W' i r * (∑ j : Fin m, W' j r * y_num j) =
            G_int.det * B_num i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have h1 : (∑ j : Fin m, ∑ r : Fin n, W' i r * (W' j r * y_num j)) =
              ∑ j : Fin m, G_int i j * y_num j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [G_int, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1]
          have h2 : (∑ j : Fin m, G_int i j * y_num j) =
              ∑ k : Fin m, (G_int * G_int.adjugate) i k * B_num k := by
            simp only [y_num, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h2, Matrix.mul_adjugate]
          rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
            (fun h => absurd (Finset.mem_univ i) h)]
          simp
        calc
          ∑ r : Fin n, (W' i r : ℚ) * xStar r
            = (∑ r : Fin n, (W' i r : ℚ) * ((∑ j : Fin m, W' j r * y_num j : ℤ) : ℚ)) /
                (den : ℚ) := by
              simp only [xStar]
              simp_rw [← mul_div_assoc]
              rw [← Finset.sum_div]
          _ = ((∑ r : Fin n, W' i r * (∑ j : Fin m, W' j r * y_num j) : ℤ) : ℚ) / (den : ℚ) := by
              congr 1; push_cast; rfl
          _ = ((G_int.det * B_num i : ℤ) : ℚ) / ((G_int.det : ℚ) * (K_nat : ℚ) ^ m) := by
              rw [hsum_int, hden_q]
          _ = B_q i := by
              simp only [B_q, Int.cast_mul]; field_simp [hGdet_ne, hKq_ne]
      have hWsum : (∑ r : Fin n, (W' i r : ℚ) *
          ∑ j : Fin m, if j.val < i.val then
            (1 / (K_nat : ℚ) ^ (j.val + 1)) * (W' j r : ℚ) else 0) =
          ∑ j : Fin m, if j.val < i.val then
            (1 / (K_nat : ℚ) ^ (j.val + 1)) * (G_int i j : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j.val < i.val
        · simp only [hji, ↓reduceIte, G_int]
          push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        · simp [hji]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      change (∑ r : Fin n, (W' i r : ℚ) * xStar r) -
          (∑ r : Fin n, (W' i r : ℚ) * ∑ j : Fin m, if j.val < i.val then
            (1 / (K_nat : ℚ) ^ (j.val + 1)) * (W' j r : ℚ) else 0) = (b' i : ℚ)
      rw [hWx, hWsum, hB_eq i]; ring
    obtain ⟨r, hsize, hform⟩ := ldl_engine W' b' L.labels L.defaultLabel M hM_pos
      hnorm' hb_bound' hmargin' xStar hfeas'
    have hcongr : ∀ x : BitString n,
        LinearDecisionList.eval ⟨W', b', L.labels, L.defaultLabel⟩ x = L.eval x := by
      intro x
      simp only [LinearDecisionList.eval_eq]
      congr 1; funext i
      rw [← hclamp_eq i x]
      cases h : linearThresholdFn (L.weights i) (b_c i) x
      · have hneg := (hlt_eq_and_margin i x).2 h
        simp only [linearThresholdFn_eq]; exact decide_eq_false (by omega)
      · have hpos := (hlt_eq_and_margin i x).1 h
        simp only [linearThresholdFn_eq]; exact decide_eq_true (by omega)
    refine ⟨r.congr hcongr, by rw [RationalNNRep.size_congr]; exact hsize, ?_⟩
    rw [RationalNNRep.resolution_congr]
    let R := vecResolution (diagGram L.weights)
    have hSmax_pow : S_max + 1 ≤ 2 ^ R := by
      have hle : S_max ≤ 2 ^ R - 1 := by
        dsimp only [S_max]
        apply Finset.sup_le
        intro i _
        have h : (∑ j : Fin n, (L.weights i j).natAbs ^ 2) + 1 ≤ 2 ^ R :=
          row_sqNorm_add_one_le_two_pow_vecResolution L.weights i
        have heq : (S_row i).natAbs = ∑ j : Fin n, (L.weights i j).natAbs ^ 2 := by
          have hcast : ((∑ j : Fin n, (L.weights i j).natAbs ^ 2 : ℕ) : ℤ) = S_row i := by
            push_cast; refine Finset.sum_congr rfl fun j _ => sq_abs (L.weights i j)
          exact_mod_cast (Int.natAbs_of_nonneg (hS_row_nn i)).trans hcast.symm
        rw [heq]; omega
      have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
      omega
    have hM_pow : M ≤ 2 ^ (R + 5) := by
      calc
        M = 25 * S_max + 3 := rfl
        _ ≤ 32 * (S_max + 1) := by omega
        _ ≤ 32 * 2 ^ R := Nat.mul_le_mul_left 32 hSmax_pow
        _ = 2 ^ (R + 5) := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; ring_nf
    have hK_pow : K_nat ≤ 2 ^ (R + 8) := by
      calc
        K_nat = 8 * M := rfl
        _ ≤ 8 * 2 ^ (R + 5) := Nat.mul_le_mul_left 8 hM_pow
        _ = 2 ^ (R + 8) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; ring_nf
    have hG_entry_le : ∀ i j : Fin m, |G_int i j| ≤ (M : ℤ) := by
      intro i j
      have h := spd_two_by_two hG_spd i j
      have hi := hG_diag i; have hj := hG_diag j
      have hsq : (G_q i j) ^ 2 ≤ (M : ℚ) ^ 2 := by
        have hi0 := spd_diag_pos hG_spd i
        have hj0 := spd_diag_pos hG_spd j
        nlinarith
      have hq : |G_q i j| ≤ (M : ℚ) := by
        rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℚ) M]
      simp only [G_q] at hq
      exact_mod_cast hq
    have hBnum_le : ∀ i : Fin m, |B_num i| ≤ (m + 2 : ℤ) * (M : ℤ) * (K_nat : ℤ) ^ m := by
      intro i
      have hsum_le : |∑ j : Fin m, if j.val < i.val then
          (K_nat : ℤ) ^ (m - 1 - j.val) * G_int i j else 0| ≤
          (m : ℤ) * (M : ℤ) * (K_nat : ℤ) ^ m := by
        calc
          _ ≤ ∑ j : Fin m, |if j.val < i.val then
              (K_nat : ℤ) ^ (m - 1 - j.val) * G_int i j else 0| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin m, (K_nat : ℤ) ^ m * (M : ℤ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
              have hpow : (K_nat : ℤ) ^ (m - 1 - j.val) ≤ (K_nat : ℤ) ^ m :=
                pow_le_pow_right₀ (by exact_mod_cast hK_nat_pos) (by omega)
              exact mul_le_mul hpow (hG_entry_le i j) (abs_nonneg _)
                (pow_nonneg (Nat.cast_nonneg _) _)
            · rw [abs_zero]; positivity
          _ = (m : ℤ) * (M : ℤ) * (K_nat : ℤ) ^ m := by simp; ring
      have hb1 : |b' i * (K_nat : ℤ) ^ m| ≤ 2 * (M : ℤ) * (K_nat : ℤ) ^ m := by
        rw [abs_mul, abs_of_nonneg (a := (K_nat : ℤ) ^ m) (pow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul_of_nonneg_right (hb_bound' i) (pow_nonneg (Nat.cast_nonneg _) _)
      have htri := abs_add_le (b' i * (K_nat : ℤ) ^ m)
        (∑ j : Fin m, if j.val < i.val then (K_nat : ℤ) ^ (m - 1 - j.val) * G_int i j else 0)
      dsimp only [B_num]; linarith
    have hy_le : ∀ i : Fin m,
        |y_num i| ≤ (m : ℤ) * (m + 2 : ℤ) * (M : ℤ) ^ m * (K_nat : ℤ) ^ m := by
      intro i
      calc
        |y_num i| ≤ ∑ j : Fin m, |G_int.adjugate i j * B_num j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (M : ℤ) ^ (m - 1) * ((m + 2 : ℤ) * (M : ℤ) * (K_nat : ℤ) ^ m) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hG_adj_le i j) (hBnum_le j) (abs_nonneg _)
            (pow_nonneg (Nat.cast_nonneg _) _)
        _ = (m : ℤ) * ((m + 2 : ℤ) * ((M : ℤ) ^ (m - 1) * (M : ℤ)) * (K_nat : ℤ) ^ m) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = (m : ℤ) * (m + 2 : ℤ) * (M : ℤ) ^ m * (K_nat : ℤ) ^ m := by
          have hexp : (M : ℤ) ^ (m - 1) * (M : ℤ) = (M : ℤ) ^ m := by
            rw [← pow_succ]; congr 1; omega
          rw [hexp]; ring
    have hW'_abs : ∀ (i : Fin m) (j : Fin n), |W' i j| ≤ (M : ℤ) := by
      intro i j
      have hsq : (W' i j) ^ 2 ≤ (M : ℤ) :=
        le_trans (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ j)) (hnorm' i)
      rcases eq_or_ne (W' i j) 0 with h0 | h0
      · simp [h0]
      · have := Int.one_le_abs h0
        have : |W' i j| ≤ |W' i j| * |W' i j| := by nlinarith
        exact le_trans (by simpa [sq_abs, sq] using this) hsq
    have hres_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin n,
        ratResolution (a j) ≤ 14 * (m + 1) * (R + 6) := by
      intro a ha j
      obtain ⟨k, rfl⟩ := hform a ha
      let xNum : ℤ := ∑ i : Fin m, W' i j * y_num i
      let tailInt : ℤ :=
        ∑ t : Fin m, if t.val < k.val then (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0
      let lastInt : ℤ :=
        if h : k.val < m then (K_nat : ℤ) ^ (m - 1 - k.val) * W' ⟨k.val, h⟩ j else 0
      let num : ℤ := xNum - G_int.det * tailInt + G_int.det * lastInt
      have ha_eq : (if h : k.val < m then
          (xStar j - ∑ t : Fin m, if t.val < k.val then
            (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) +
            (1 / (K_nat : ℚ) ^ (k.val + 1)) * (W' ⟨k.val, h⟩ j : ℚ)
        else
          xStar j - ∑ t : Fin m, if t.val < m then
            (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) =
          (num : ℚ) / (den : ℚ) := by
        have hD_q : (D_nat : ℚ) = (G_int.det : ℚ) := by
          calc
            (D_nat : ℚ) = ((D_nat : ℤ) : ℚ) := by simp
            _ = (G_int.det : ℚ) := by rw [hD_eq]
        have hden_q : (den : ℚ) = (G_int.det : ℚ) * (K_nat : ℚ) ^ m := by
          simp only [den, Nat.cast_mul, Nat.cast_pow, hD_q]
        have hden_ne : (den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
        rw [eq_div_iff hden_ne]
        have hmul_sum : ∀ b : ℕ, b ≤ m →
            (∑ t : Fin m, if t.val < b then
              (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (K_nat : ℚ) ^ m =
              ((∑ t : Fin m, if t.val < b then
                (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0 : ℤ) : ℚ) := by
          intro b _
          rw [Finset.sum_mul]; push_cast
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs
          · have hexp : (K_nat : ℚ) ^ m =
                (K_nat : ℚ) ^ (t.val + 1) * (K_nat : ℚ) ^ (m - 1 - t.val) := by
              rw [← pow_add]; congr 1; omega
            rw [hexp]; field_simp [hKq_ne]
          · simp
        have hxStar_mul : xStar j * (den : ℚ) = (xNum : ℚ) := by
          simp only [xStar, xNum]; field_simp [hden_ne]
        by_cases hkm : k.val < m
        · simp only [hkm, ↓reduceDIte, num, tailInt, lastInt]
          have h1 := hmul_sum k.val (le_of_lt hkm)
          have hexp : (K_nat : ℚ) ^ m =
              (K_nat : ℚ) ^ (k.val + 1) * (K_nat : ℚ) ^ (m - 1 - k.val) := by
            rw [← pow_add]; congr 1; omega
          have h2 : (1 / (K_nat : ℚ) ^ (k.val + 1)) * (W' ⟨k.val, hkm⟩ j : ℚ) * (den : ℚ) =
              (G_int.det : ℚ) * ((K_nat : ℚ) ^ (m - 1 - k.val) * (W' ⟨k.val, hkm⟩ j : ℚ)) := by
            rw [hden_q, hexp]; field_simp [hKq_ne]
          have h3 : (∑ t : Fin m, if t.val < k.val then
              (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (den : ℚ) =
              (G_int.det : ℚ) * ((∑ t : Fin m, if t.val < k.val then
                (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0 : ℤ) : ℚ) := by
            rw [hden_q]
            calc
              _ = (G_int.det : ℚ) * ((∑ t : Fin m, if t.val < k.val then
                  (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (K_nat : ℚ) ^ m) := by
                ring
              _ = _ := by rw [h1]
          rw [add_mul, sub_mul, hxStar_mul, h3, h2]
          push_cast; ring
        · have hkm_eq : k.val = m := by omega
          simp only [hkm, ↓reduceDIte, num, tailInt, lastInt]
          rw [hkm_eq]
          have h1 := hmul_sum m (le_refl m)
          have h3 : (∑ t : Fin m, if t.val < m then
              (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (den : ℚ) =
              (G_int.det : ℚ) * ((∑ t : Fin m, if t.val < m then
                (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0 : ℤ) : ℚ) := by
            rw [hden_q]
            calc
              _ = (G_int.det : ℚ) * ((∑ t : Fin m, if t.val < m then
                  (1 / (K_nat : ℚ) ^ (t.val + 1)) * (W' t j : ℚ) else 0) * (K_nat : ℚ) ^ m) := by
                ring
              _ = _ := by rw [h1]
          rw [sub_mul, hxStar_mul, h3]; push_cast; ring
      dsimp only
      dsimp only [K_nat] at ha_eq
      rw [ha_eq]
      have hxNum_le :
          |xNum| ≤ (m : ℤ) ^ 2 * (m + 2 : ℤ) * (M : ℤ) ^ (m + 1) * (K_nat : ℤ) ^ m := by
        calc
          |xNum| ≤ ∑ i : Fin m, |W' i j * y_num i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m,
              (M : ℤ) * ((m : ℤ) * (m + 2 : ℤ) * (M : ℤ) ^ m * (K_nat : ℤ) ^ m) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hW'_abs i j) (hy_le i) (abs_nonneg _) (Nat.cast_nonneg M)
          _ = (m : ℤ) ^ 2 * (m + 2 : ℤ) * (M : ℤ) ^ (m + 1) * (K_nat : ℤ) ^ m := by
            simp [pow_succ]; ring
      have htail_le : |tailInt| ≤ (m : ℤ) * (M : ℤ) * (K_nat : ℤ) ^ m := by
        calc
          |tailInt| ≤ ∑ t : Fin m,
              |if t.val < k.val then (K_nat : ℤ) ^ (m - 1 - t.val) * W' t j else 0| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin m, (K_nat : ℤ) ^ m * (M : ℤ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs
            · rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
              have hpow : (K_nat : ℤ) ^ (m - 1 - t.val) ≤ (K_nat : ℤ) ^ m :=
                pow_le_pow_right₀ (by exact_mod_cast hK_nat_pos) (by omega)
              exact mul_le_mul hpow (hW'_abs t j) (abs_nonneg _)
                (pow_nonneg (Nat.cast_nonneg _) _)
            · rw [abs_zero]; positivity
          _ = (m : ℤ) * (M : ℤ) * (K_nat : ℤ) ^ m := by simp; ring
      have hlast_le : |lastInt| ≤ (M : ℤ) * (K_nat : ℤ) ^ m := by
        dsimp only [lastInt]
        split_ifs with hk
        · rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
          have hpow : (K_nat : ℤ) ^ (m - 1 - k.val) ≤ (K_nat : ℤ) ^ m :=
            pow_le_pow_right₀ (by exact_mod_cast hK_nat_pos) (by omega)
          have := mul_le_mul hpow (hW'_abs ⟨k.val, hk⟩ j) (abs_nonneg _)
            (pow_nonneg (Nat.cast_nonneg _) _)
          linarith
        · rw [abs_zero]; positivity
      have hnum_abs :
          |num| ≤ ((m : ℤ) ^ 2 * (m + 2 : ℤ) + m + 1) * (M : ℤ) ^ (m + 1) * (K_nat : ℤ) ^ m := by
        have htri1 := abs_add_le (xNum - G_int.det * tailInt) (G_int.det * lastInt)
        have htri2 := abs_sub xNum (G_int.det * tailInt)
        have h2 : |G_int.det * tailInt| ≤ (m : ℤ) * (M : ℤ) ^ (m + 1) * (K_nat : ℤ) ^ m := by
          rw [abs_mul, abs_of_pos hG_det_pos]
          have := mul_le_mul hG_det_le htail_le (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
          rw [pow_succ]; linarith
        have h3 : |G_int.det * lastInt| ≤ (M : ℤ) ^ (m + 1) * (K_nat : ℤ) ^ m := by
          rw [abs_mul, abs_of_pos hG_det_pos]
          have := mul_le_mul hG_det_le hlast_le (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
          rw [pow_succ]; linarith
        dsimp only [num]; linarith
      have hnum_nat : num.natAbs ≤ (m ^ 2 * (m + 2) + m + 1) * M ^ (m + 1) * K_nat ^ m := by
        have hcast : (num.natAbs : ℤ) ≤
            (((m ^ 2 * (m + 2) + m + 1) * M ^ (m + 1) * K_nat ^ m : ℕ) : ℤ) := by
          zify; exact hnum_abs
        exact_mod_cast hcast
      have hm_poly : m ^ 2 * (m + 2) + m + 2 ≤ 2 ^ (4 * (m + 1)) := by
        have hlt : m < 2 ^ m := Nat.lt_two_pow_self
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hpow : 2 ^ (4 * (m + 1)) = 16 * (2 ^ m) ^ 4 := by
          rw [mul_add, mul_one, pow_add, mul_comm 4 m, pow_mul]; norm_num; ring
        have hsq : m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left (le_of_lt hlt) 2
        have hcube : m ^ 2 * (m + 2) ≤ 3 * (2 ^ m) ^ 3 := by
          have : m + 2 ≤ 3 * 2 ^ m := by omega
          calc
            m ^ 2 * (m + 2) ≤ (2 ^ m) ^ 2 * (3 * 2 ^ m) := Nat.mul_le_mul hsq this
            _ = 3 * (2 ^ m) ^ 3 := by ring
        have h34 : (2 ^ m) ^ 3 ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_right h1 (by omega)
        have h14 : 2 ^ m ≤ (2 ^ m) ^ 4 := by
          simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 4 by omega)
        omega
      have hD_le_nat : D_nat ≤ M ^ m := by
        have : (D_nat : ℤ) ≤ ((M ^ m : ℕ) : ℤ) := by rw [hD_eq]; push_cast; exact hG_det_le
        exact_mod_cast this
      apply ratResolution_div_le num den hden_pos
      · have hexp1 : 4 * (m + 1) + (m + 1) * (R + 5) + m * (R + 8) ≤ 14 * (m + 1) * (R + 6) := by
          have hle1 : m * (R + 8) ≤ (m + 1) * (R + 8) := Nat.mul_le_mul_right _ (Nat.le_succ m)
          have hle2 : 4 * (m + 1) + (m + 1) * (R + 5) + (m + 1) * (R + 8) =
              (m + 1) * (2 * R + 17) := by ring
          have hle3 : 2 * R + 17 ≤ 14 * (R + 6) := by omega
          calc
            4 * (m + 1) + (m + 1) * (R + 5) + m * (R + 8)
              ≤ (m + 1) * (2 * R + 17) := by omega
            _ ≤ (m + 1) * (14 * (R + 6)) := Nat.mul_le_mul_left _ hle3
            _ = 14 * (m + 1) * (R + 6) := by ring
        calc
          num.natAbs + 1 ≤ (m ^ 2 * (m + 2) + m + 1) * M ^ (m + 1) * K_nat ^ m + 1 := by omega
          _ ≤ (m ^ 2 * (m + 2) + m + 2) * M ^ (m + 1) * K_nat ^ m := by
            have hpos_mk : 1 ≤ M ^ (m + 1) * K_nat ^ m :=
              Nat.mul_pos (pow_pos (by omega) _) (pow_pos hK_nat_pos _)
            have heq : (m ^ 2 * (m + 2) + m + 2) * M ^ (m + 1) * K_nat ^ m =
                (m ^ 2 * (m + 2) + m + 1) * M ^ (m + 1) * K_nat ^ m + M ^ (m + 1) * K_nat ^ m := by
              ring
            omega
          _ ≤ 2 ^ (4 * (m + 1)) * (2 ^ (R + 5)) ^ (m + 1) * (2 ^ (R + 8)) ^ m :=
            Nat.mul_le_mul (Nat.mul_le_mul hm_poly (Nat.pow_le_pow_left hM_pow _))
              (Nat.pow_le_pow_left hK_pow _)
          _ = 2 ^ (4 * (m + 1) + (m + 1) * (R + 5) + m * (R + 8)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
          _ ≤ 2 ^ (14 * (m + 1) * (R + 6)) :=
            Nat.pow_le_pow_right (by norm_num) hexp1
      · have hexp2 : 1 + m * (R + 5) + m * (R + 8) ≤ 14 * (m + 1) * (R + 6) := by
          have hle1 : m * (R + 5) + m * (R + 8) = m * (2 * R + 13) := by ring
          have hle2 : m * (2 * R + 13) ≤ (m + 1) * (2 * R + 13) :=
            Nat.mul_le_mul_right _ (Nat.le_succ m)
          have hle3 : (m + 1) * (2 * R + 14) = (m + 1) * (2 * R + 13) + (m + 1) := by ring
          have hle4 : 2 * R + 14 ≤ 14 * (R + 6) := by omega
          calc
            1 + m * (R + 5) + m * (R + 8)
              ≤ (m + 1) * (2 * R + 14) := by omega
            _ ≤ (m + 1) * (14 * (R + 6)) := Nat.mul_le_mul_left _ hle4
            _ = 14 * (m + 1) * (R + 6) := by ring
        calc
          den + 1 = D_nat * K_nat ^ m + 1 := rfl
          _ ≤ 2 * M ^ m * K_nat ^ m := by
            have h1 : D_nat * K_nat ^ m ≤ M ^ m * K_nat ^ m :=
              Nat.mul_le_mul_right _ hD_le_nat
            have h2 : 1 ≤ M ^ m * K_nat ^ m :=
              Nat.mul_pos (pow_pos (by omega) _) (pow_pos hK_nat_pos _)
            have heq : 2 * M ^ m * K_nat ^ m = M ^ m * K_nat ^ m + M ^ m * K_nat ^ m := by ring
            omega
          _ ≤ 2 * (2 ^ (R + 5)) ^ m * (2 ^ (R + 8)) ^ m :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM_pow _))
              (Nat.pow_le_pow_left hK_pow _)
          _ = 2 ^ (1 + m * (R + 5) + m * (R + 8)) := by
            rw [← pow_mul, ← pow_mul, mul_comm (R + 5) m, mul_comm (R + 8) m,
              ← pow_succ', ← pow_add]
            congr 1; ring
          _ ≤ 2 ^ (14 * (m + 1) * (R + 6)) :=
            Nat.pow_le_pow_right (by norm_num) hexp2
    exact RationalNNRep.resolution_le r
      (fun p hp j => hres_entry p (Finset.mem_union_left _ hp) j)
      (fun q hq j => hres_entry q (Finset.mem_union_right _ hq) j)

/-- **Corollary 5.1 (`cor:sym_ldl`)**: Every symmetric Boolean function `f` with `I(f)` constant
Hamming-weight intervals satisfies `NN(f) ≤ I(f)`. -/
theorem corollary_sym_ldl {n : ℕ} (f : BooleanFunction n) (hf : f.IsSymmetric) :
    nnComplexity f ≤ intervalCount f := by
  let k : ℕ := (rightBoundaries f).card
  have hk_le : k ≤ n := by
    have hsub : rightBoundaries f ⊆ Finset.range n := Finset.filter_subset _ _
    exact le_trans (Finset.card_le_card hsub) (by simp)
  let emb : Fin k ↪o ℕ := (rightBoundaries f).orderEmbOfFin rfl
  let L : LinearDecisionList k n :=
    { weights := fun _ _ => -1
      biases := fun i => -(emb i : ℤ)
      labels := fun i => symProfile f (emb i)
      defaultLabel := symProfile f n }
  have hL_eval : ∀ x : BitString n, L.eval x = f x := by
    intro x
    have hdot : ∀ i : Fin k, dotBit (L.weights i) x = -(BitString.weight x : ℤ) := by
      intro i
      simp only [L, dotBit_eq, BitString.weight, neg_mul, one_mul, Finset.sum_neg_distrib]
      congr 1
      have hcard : ((Finset.univ.filter fun j : Fin n => x j = true).card : ℤ) =
          ∑ j : Fin n, bitVal (R := ℤ) (x j) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp [bitVal_eq]
      exact hcard.symm
    have hguard : ∀ i : Fin k,
        linearThresholdFn (L.weights i) (L.biases i) x = decide (BitString.weight x ≤ emb i) := by
      intro i
      simp only [linearThresholdFn_eq]
      rw [hdot i]
      simp only [L, neg_le_neg_iff, Int.ofNat_le]
    rw [← symProfile_weight_eq hf x]
    rcases evalDecisionListAux_spec
        (fun i => linearThresholdFn (L.weights i) (L.biases i) x) L.labels L.defaultLabel with
      ⟨i, hprev, hi, heval⟩ | ⟨hall, heval⟩
    · rw [LinearDecisionList.eval_eq, heval]
      change symProfile f (emb i) = symProfile f (BitString.weight x)
      have hwi : BitString.weight x ≤ emb i := by
        rw [hguard i] at hi; exact of_decide_eq_true hi
      symm
      apply symProfile_eq_of_no_rightBoundary f hwi
      · have hmem : emb i ∈ rightBoundaries f := (rightBoundaries f).orderEmbOfFin_mem rfl i
        have := (Finset.mem_filter.mp hmem).1
        rw [Finset.mem_range] at this; omega
      · intro r hr1 hr2 hrmem
        obtain ⟨j, hj⟩ : ∃ j : Fin k, emb j = r := by
          have : r ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact hrmem
          exact this
        have hlt_ij : j < i := emb.lt_iff_lt.mp (by rw [hj]; exact hr2)
        have hf_j := hprev j hlt_ij
        rw [hguard j, hj, decide_eq_false_iff_not] at hf_j
        exact hf_j hr1
    · rw [LinearDecisionList.eval_eq, heval]
      change symProfile f n = symProfile f (BitString.weight x)
      symm
      apply symProfile_eq_of_no_rightBoundary f (BitString.weight_le_length x) (le_refl n)
      intro r hr1 _ hrmem
      obtain ⟨j, hj⟩ : ∃ j : Fin k, emb j = r := by
        have : r ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hrmem
        exact this
      have hf_j := hall j
      rw [hguard j, hj, decide_eq_false_iff_not] at hf_j
      exact hf_j hr1
  obtain ⟨r, hsize, _⟩ := theorem_ldl_generalized hk_le L
  have hle : nnComplexity f ≤ (r.congr hL_eval).size :=
    RationalNNRep.nnComplexity_le (r.congr hL_eval)
  have hsz : (r.congr hL_eval).size = r.size := RationalNNRep.size_congr hL_eval r
  rw [hsz] at hle
  exact le_trans hle hsize

/-- Minimum Linear Decision List depth `LDL(f)` computing a Boolean function `f`. -/
@[expose] noncomputable def ldlComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf { m : ℕ | ∃ L : LinearDecisionList m n, ∀ x : BitString n, L.eval x = f x }

/-- **Conjecture 1 (Section 4)**: For every Boolean function `f`, `NN(f) ≤ LDL(f) + 1`. -/
@[expose] def ldlNNConjecture : Prop :=
  ∀ {n : ℕ} (f : BooleanFunction n), nnComplexity f ≤ ldlComplexity f + 1

/-- Every Boolean function `f : BooleanFunction n` is computed by some Linear Decision List
(of depth at most `2^n`, enumerating all binary inputs). -/
theorem exists_linearDecisionList {n : ℕ} (f : BooleanFunction n) :
    ∃ (m : ℕ) (L : LinearDecisionList m n), ∀ x : BitString n, L.eval x = f x := by
  classical
  let m := Fintype.card (BitString n)
  let e : Fin m ≃ BitString n := (Fintype.equivFin (BitString n)).symm
  let L : LinearDecisionList m n :=
    { weights := fun i r => if e i r then 1 else -1
      biases := fun i => (BitString.weight (e i) : ℤ)
      labels := fun i => f (e i)
      defaultLabel := false }
  refine ⟨m, L, fun x => ?_⟩
  have hguard : ∀ i : Fin m,
      linearThresholdFn (L.weights i) (L.biases i) x = decide (x = e i) := by
    intro i
    simp only [linearThresholdFn_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hdot : dotBit (L.weights i) x =
        ((Finset.univ.filter fun r => x r = true ∧ e i r = true).card : ℤ) -
          ((Finset.univ.filter fun r => x r = true ∧ e i r = false).card : ℤ) := by
      simp only [L, dotBit_eq]
      have hpt : ∀ r : Fin n,
          (if e i r then (1 : ℤ) else -1) * bitVal (x r) =
            (if x r = true ∧ e i r = true then (1 : ℤ) else 0) -
              (if x r = true ∧ e i r = false then (1 : ℤ) else 0) := by
        intro r; cases x r <;> cases e i r <;> simp [bitVal_eq]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]
    have hwt : (BitString.weight (e i) : ℤ) =
        ((Finset.univ.filter fun r => x r = true ∧ e i r = true).card : ℤ) +
          ((Finset.univ.filter fun r => x r = false ∧ e i r = true).card : ℤ) := by
      simp only [BitString.weight]
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin n => x r = true ∧ e i r = true)
          (Finset.univ.filter fun r : Fin n => x r = false ∧ e i r = true) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have a := (Finset.mem_filter.mp h1).2.1
        have b := (Finset.mem_filter.mp h2).2.1
        rw [a] at b; exact Bool.noConfusion b
      have hunion : (Finset.univ.filter fun r : Fin n => x r = true ∧ e i r = true) ∪
          (Finset.univ.filter fun r : Fin n => x r = false ∧ e i r = true) =
          Finset.univ.filter fun r : Fin n => e i r = true := by
        ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases x r <;> simp
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    rw [hdot]
    dsimp only [L]
    rw [hwt]
    constructor
    · intro hle
      have hc1 :
          (Finset.univ.filter fun r : Fin n => x r = true ∧ e i r = false).card = 0 := by omega
      have hc2 :
          (Finset.univ.filter fun r : Fin n => x r = false ∧ e i r = true).card = 0 := by omega
      funext r
      cases hx : x r <;> cases he : e i r
      · rfl
      · exfalso
        have hmem : r ∈ Finset.univ.filter fun r : Fin n => x r = false ∧ e i r = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, he⟩
        have := Finset.card_pos.mpr ⟨r, hmem⟩; omega
      · exfalso
        have hmem : r ∈ Finset.univ.filter fun r : Fin n => x r = true ∧ e i r = false :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, he⟩
        have := Finset.card_pos.mpr ⟨r, hmem⟩; omega
      · rfl
    · intro hEq; subst hEq
      have h1 : (Finset.univ.filter fun r : Fin n => e i r = true ∧ e i r = false).card = 0 := by
        simp
      have h2 : (Finset.univ.filter fun r : Fin n => e i r = false ∧ e i r = true).card = 0 := by
        simp
      omega
  rcases evalDecisionListAux_spec
      (fun i => linearThresholdFn (L.weights i) (L.biases i) x) L.labels L.defaultLabel with
    ⟨i, _, hi, heval⟩ | ⟨hall, _⟩
  · rw [LinearDecisionList.eval_eq, heval]
    rw [hguard i] at hi
    have hx : x = e i := of_decide_eq_true hi
    simp [L, hx]
  · exfalso
    have h := hall (e.symm x)
    rw [hguard (e.symm x), Equiv.apply_symm_apply] at h
    simp at h

/-- **Partial theorem for Conjecture 1 (Section 4)**: Whenever `LDL(f) ≤ n`,
`NN(f) ≤ LDL(f) + 1`. -/
theorem nnComplexity_le_ldlComplexity_add_one {n : ℕ} (f : BooleanFunction n)
    (h : ldlComplexity f ≤ n) :
    nnComplexity f ≤ ldlComplexity f + 1 := by
  have hne :
      { m : ℕ | ∃ L : LinearDecisionList m n, ∀ x : BitString n, L.eval x = f x }.Nonempty := by
    obtain ⟨m, L, hL⟩ := exists_linearDecisionList f
    exact ⟨m, L, hL⟩
  obtain ⟨L, hL⟩ := Nat.sInf_mem hne
  obtain ⟨r, hsize, _⟩ := theorem_ldl_generalized h L
  have hle : nnComplexity f ≤ (r.congr hL).size := RationalNNRep.nnComplexity_le (r.congr hL)
  have hsz : (r.congr hL).size = r.size := RationalNNRep.size_congr hL r
  rw [hsz] at hle
  exact le_trans hle hsize

end Papers.arxiv_2402_08751
