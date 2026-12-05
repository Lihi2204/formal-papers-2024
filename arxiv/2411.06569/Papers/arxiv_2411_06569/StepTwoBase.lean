module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.StepOneAutomaton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Step 2 base machinery: Subset-padding monotonicity and single-`ξ`-pattern transfer

This module builds the foundations for the Step-2 product sparsification automaton of Section 3.2
(`main.tex:675, 780-805`, `Product_sparsification.pdf`) of `arXiv:2411.06569`:

1. **Subset-padding monotonicity** (`sparsifyProd_subset_mono`, Remark 1 `main.tex:675, 805`):
   enlarging the non-commutative index set `J₀ ⊆ J` preserves non-zeroness of a sum of
   partially-abelianized homogeneous products.
2. The `(4s - 1)`-state boundary-respecting Step-2 substitution automaton (`StepTwoState`,
   `card_stepTwoState`, `stepTwoAutomaton`), coefficient/algebra lifts (`liftZetaCoeff`,
   `liftZetaAlg`), and gap-counter `χ`-signatures (`chiExp`, `chiMonomial`, `chiExp_injective`).
3. Exact single-`XiPattern` block transfer (`stepTwoAutomaton_evalWord_xiPattern`) and
   equivalence of `partialChiMonomial` with `chiMonomial` at `#J = s - 1`
   (`partialChiMonomial_eq_chiMonomial`).
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Subset padding monotonicity (Remark 1, `main.tex:675, 805`) -/

/-- Split a word along block lengths `deg j` for `j ∈ js` and abelianize only blocks `j ∉ J₀`. -/
private noncomputable def collapseWordAux {K : Type*} [CommSemiring K] {k D₂ : ℕ}
    (deg : Fin D₂ → ℕ) (J₀ : Finset (Fin D₂)) :
    List (Fin D₂) → List (Fin k) → FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)
  | [], _ => 1
  | j :: js, l =>
    let headWord := FreeMonoid.ofList (l.take (deg j))
    let tailVal := collapseWordAux deg J₀ js (l.drop (deg j))
    if j ∈ J₀ then
      (FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) headWord) * tailVal
    else
      abelianize (FreeMonoid.lift (FreeAlgebra.ι K) headWord : FreeAlgebra K (Fin k)) • tailVal

/-- Action of `collapseWordAux` on a concatenation of words whose lengths match `deg`. -/
private theorem collapseWordAux_concat {K : Type*} [CommSemiring K] {k D₂ : ℕ}
    (deg : Fin D₂ → ℕ) (J₀ : Finset (Fin D₂)) :
    ∀ (m : ℕ) (idx : Fin m → Fin D₂) (ws : Fin m → FreeMonoid (Fin k)),
      (∀ t : Fin m, (ws t).toList.length = deg (idx t)) →
      collapseWordAux (K := K) deg J₀ (List.ofFn idx) ((List.ofFn ws).prod).toList =
        (List.ofFn fun t : Fin m =>
          if idx t ∈ J₀ then
            FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) (ws t)
          else
            algebraMap (MvPolynomial (Fin k) K) _
              (abelianize
                (FreeMonoid.lift (FreeAlgebra.ι K) (ws t) : FreeAlgebra K (Fin k)))).prod := by
  intro m
  induction m with
  | zero => intro _ _ _; simp [collapseWordAux]
  | succ m ih =>
    intro idx ws hlen
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, FreeMonoid.toList_mul, collapseWordAux,
      List.take_left' (hlen 0), List.drop_left' (hlen 0), FreeMonoid.ofList_toList,
      ih (fun t => idx t.succ) (fun t => ws t.succ) (fun t => hlen t.succ)]
    rw [List.ofFn_succ, List.prod_cons]
    split_ifs
    · rfl
    · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **Subset-padding monotonicity (`Remark 1`, `main.tex:675, 805`)**: if `J₀ ⊆ J ⊆ Fin D₂` and
all factors `Q i j` are homogeneous of degree `deg j`, then keeping the larger subset `J`
non-commutative preserves non-zeroness of `∑ i, β i • sparsifyProd (Q i) J₀`. -/
theorem sparsifyProd_subset_mono {K : Type*} [CommSemiring K] {k s D₂ : ℕ}
    {deg : Fin D₂ → ℕ} (β : Fin s → K) (Q : Fin s → Fin D₂ → FreeAlgebra K (Fin k))
    (hhom : ∀ i j, (Q i j).IsHomogeneous (deg j))
    {J₀ J : Finset (Fin D₂)} (hsub : J₀ ⊆ J)
    (hne : ∑ i : Fin s, β i • sparsifyProd (Q i) J₀ ≠ 0) :
    ∑ i : Fin s, β i • sparsifyProd (Q i) J ≠ 0 := by
  classical
  let js : List (Fin D₂) := (List.finRange D₂).filter fun j => decide (j ∈ J)
  let jAt : Fin js.length → Fin D₂ := fun t => js[t.1]
  have hjs_ofFn : List.ofFn jAt = js := List.ext_getElem (by simp) fun _ _ _ => by simp [jAt]
  let Φ : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k) →
      FreeAlgebra (MvPolynomial (Fin k) K) (Fin k) := fun f =>
    ∑ w ∈ wordSupport f, FreeAlgebra.coeff w f • collapseWordAux (K := K) deg J₀ js w.toList
  have hΦ_zero : Φ 0 = 0 := by
    have hempty : wordSupport (0 : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)) = ∅ := by
      ext w; simp [mem_wordSupport]
    simp [Φ, hempty]
  have hΦ_add : ∀ f g, Φ (f + g) = Φ f + Φ g := by
    intro f g
    have hsup : wordSupport (f + g) ⊆ wordSupport f ∪ wordSupport g := by
      intro w hw
      rw [mem_wordSupport, map_add] at hw
      rw [Finset.mem_union, mem_wordSupport, mem_wordSupport]
      by_contra h; push Not at h; exact hw (by rw [h.1, h.2, add_zero])
    have hexp : ∀ (u : Finset (FreeMonoid (Fin k)))
        (h : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)), wordSupport h ⊆ u →
        Φ h = ∑ w ∈ u, FreeAlgebra.coeff w h • collapseWordAux (K := K) deg J₀ js w.toList := by
      intro u h hu
      exact Finset.sum_subset hu fun w _ hw => by rw [mem_wordSupport, not_not] at hw; simp [hw]
    rw [hexp (wordSupport f ∪ wordSupport g) (f + g) hsup,
      hexp (wordSupport f ∪ wordSupport g) f Finset.subset_union_left,
      hexp (wordSupport f ∪ wordSupport g) g Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by rw [map_add, add_smul]
  have hΦ_sum : ∀ {ι : Type} (u : Finset ι)
      (g : ι → FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)),
      Φ (∑ i ∈ u, g i) = ∑ i ∈ u, Φ (g i) := by
    intro ι u g
    induction u using Finset.induction_on with
    | empty => simpa using hΦ_zero
    | insert a u ha ih => rw [Finset.sum_insert ha, hΦ_add, ih, Finset.sum_insert ha]
  have hΦ_smul : ∀ (p : MvPolynomial (Fin k) K)
      (f : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)), Φ (p • f) = p • Φ f := by
    intro p f
    have hsup : wordSupport (p • f) ⊆ wordSupport f := by
      intro w hw
      rw [mem_wordSupport, map_smul, smul_eq_mul] at hw
      exact mem_wordSupport.mpr (right_ne_zero_of_mul hw)
    dsimp only [Φ]
    rw [Finset.smul_sum, Finset.sum_subset hsup fun w _ hw => by
      rw [mem_wordSupport, not_not] at hw; simp [hw]]
    refine Finset.sum_congr rfl fun w _ => by rw [map_smul, smul_eq_mul, smul_smul]
  have hΦ_mon : ∀ w : FreeMonoid (Fin k),
      Φ (FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) w) =
        collapseWordAux (K := K) deg J₀ js w.toList := by
    intro w
    have hsup : wordSupport
        (FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) w) ⊆ {w} := by
      intro u hu
      rw [mem_wordSupport, FreeAlgebra.coeff_lift_ι, Finsupp.single_apply] at hu
      rw [Finset.mem_singleton]
      by_contra hne; simp [Ne.symm hne] at hu
    dsimp only [Φ]
    rw [Finset.sum_subset hsup fun u _ hu => by
      rw [mem_wordSupport, not_not] at hu; simp [hu], Finset.sum_singleton]
    simp [FreeAlgebra.coeff_lift_ι]
  have hΦ_sp : ∀ i : Fin s, Φ (sparsifyProd (Q i) J) = sparsifyProd (Q i) J₀ := by
    intro i
    rw [sparsifyProd_eq_smul (Q i) J, hΦ_smul]
    have hnc_eq : (List.ofFn fun j : Fin D₂ =>
        if j ∈ J then liftToCommScalars (Q i j) else 1).prod =
        (List.ofFn fun t : Fin js.length => liftToCommScalars (Q i (jAt t))).prod := by
      have hgen : ∀ l : List (Fin D₂),
          (l.map fun j => if j ∈ J then liftToCommScalars (Q i j) else 1).prod =
            ((l.filter fun j => decide (j ∈ J)).map fun j => liftToCommScalars (Q i j)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [List.map_cons, List.prod_cons, List.filter_cons, iht]
          by_cases ha : a ∈ J <;> simp [ha]
      have h1 : (List.ofFn fun j : Fin D₂ =>
            if j ∈ J then liftToCommScalars (Q i j) else 1) =
          (List.finRange D₂).map fun j => if j ∈ J then liftToCommScalars (Q i j) else 1 :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      have h2 : (List.ofFn fun t : Fin js.length => liftToCommScalars (Q i (jAt t))) =
          js.map fun j => liftToCommScalars (Q i j) :=
        List.ext_getElem (by simp) fun _ _ _ => by simp [jAt]
      rw [h1, h2, hgen]
    rw [hnc_eq]
    have hexp_lhs : ∀ (m : ℕ) (P : Fin m → FreeAlgebra K (Fin k)),
        (List.ofFn fun t : Fin m => liftToCommScalars (P t)).prod =
          ∑ ws ∈ Fintype.piFinset (fun t : Fin m => wordSupport (P t)),
            (MvPolynomial.C (σ := Fin k) (∏ t : Fin m, FreeAlgebra.coeff (ws t) (P t))) •
              (FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) (List.ofFn ws).prod) := by
      intro m
      induction m with
      | zero =>
        intro P
        have hpi : Fintype.piFinset (fun t : Fin 0 => wordSupport (P t)) = {Fin.elim0} := by
          ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => funext fun x => x.elim0, fun _ x => x.elim0⟩
        rw [hpi, Finset.sum_singleton]; simp
      | succ m ih =>
        intro P
        rw [List.ofFn_succ, List.prod_cons]
        have hhead : liftToCommScalars (P 0) =
            ∑ w ∈ wordSupport (P 0), (MvPolynomial.C (σ := Fin k) (FreeAlgebra.coeff w (P 0))) •
              FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) w := by
          conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [map_smul, liftToCommScalars_monomial,
            ← algebraMap_smul (MvPolynomial (Fin k) K)]
          rfl
        rw [hhead, ih (fun t => P t.succ), Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
          (fun p hp => by
            rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
            intro t; cases t using Fin.cases
            · simpa using hp.1
            · simpa using (Fintype.mem_piFinset.mp hp.2) _)
          (fun _ _ _ _ h => by
            ext1
            · simpa using congrFun h 0
            · funext t; simpa using congrFun h t.succ)
          (fun ws hws => by
            rw [Fintype.mem_piFinset] at hws
            refine ⟨(ws 0, fun t => ws t.succ), Finset.mem_product.mpr ⟨hws 0,
              Fintype.mem_piFinset.mpr fun t => hws t.succ⟩, ?_⟩
            funext t; cases t using Fin.cases <;> simp)
          (fun p _ => by
            simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
              List.prod_cons])
    have hexp_rhs : ∀ (m : ℕ) (idx : Fin m → Fin D₂) (P : Fin m → FreeAlgebra K (Fin k)),
        (List.ofFn fun t : Fin m =>
          if idx t ∈ J₀ then liftToCommScalars (P t)
          else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (P t))).prod =
        ∑ ws ∈ Fintype.piFinset (fun t : Fin m => wordSupport (P t)),
          (MvPolynomial.C (σ := Fin k) (∏ t : Fin m, FreeAlgebra.coeff (ws t) (P t))) •
            (List.ofFn fun t : Fin m =>
              if idx t ∈ J₀ then
                FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) (ws t)
              else
                algebraMap (MvPolynomial (Fin k) K) _
                  (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ws t) :
                    FreeAlgebra K (Fin k)))).prod := by
      intro m
      induction m with
      | zero =>
        intro idx P
        have hpi : Fintype.piFinset (fun t : Fin 0 => wordSupport (P t)) = {Fin.elim0} := by
          ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => funext fun x => x.elim0, fun _ x => x.elim0⟩
        rw [hpi, Finset.sum_singleton]; simp
      | succ m ih =>
        intro idx P
        rw [List.ofFn_succ, List.prod_cons]
        have hhead : (if idx 0 ∈ J₀ then liftToCommScalars (P 0)
            else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (P 0))) =
            ∑ w ∈ wordSupport (P 0), (MvPolynomial.C (σ := Fin k) (FreeAlgebra.coeff w (P 0))) •
              (if idx 0 ∈ J₀ then
                FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) w
              else
                algebraMap (MvPolynomial (Fin k) K) _
                  (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) w :
                    FreeAlgebra K (Fin k)))) := by
          split_ifs
          · conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0)]
            rw [map_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [map_smul, liftToCommScalars_monomial,
              ← algebraMap_smul (MvPolynomial (Fin k) K)]
            rfl
          · conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0)]
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [map_smul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              ← algebraMap_smul (MvPolynomial (Fin k) K), smul_smul,
              Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.smul_eq_C_mul]
        rw [hhead, ih (fun t => idx t.succ) (fun t => P t.succ), Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
          (fun p hp => by
            rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
            intro t; cases t using Fin.cases
            · simpa using hp.1
            · simpa using (Fintype.mem_piFinset.mp hp.2) _)
          (fun _ _ _ _ h => by
            ext1
            · simpa using congrFun h 0
            · funext t; simpa using congrFun h t.succ)
          (fun ws hws => by
            rw [Fintype.mem_piFinset] at hws
            refine ⟨(ws 0, fun t => ws t.succ), Finset.mem_product.mpr ⟨hws 0,
              Fintype.mem_piFinset.mpr fun t => hws t.succ⟩, ?_⟩
            funext t; cases t using Fin.cases <;> simp)
          (fun p _ => by
            simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
              List.prod_cons])
    have hΦ_nc : Φ (List.ofFn fun t : Fin js.length => liftToCommScalars (Q i (jAt t))).prod =
        (List.ofFn fun t : Fin js.length =>
          if jAt t ∈ J₀ then liftToCommScalars (Q i (jAt t))
          else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (Q i (jAt t)))).prod := by
      rw [hexp_lhs js.length (fun t => Q i (jAt t)), hΦ_sum,
        hexp_rhs js.length jAt (fun t => Q i (jAt t))]
      refine Finset.sum_congr rfl fun ws hws => ?_
      rw [hΦ_smul, hΦ_mon]
      congr 1
      rw [show collapseWordAux deg J₀ js (List.ofFn ws).prod.toList =
          collapseWordAux deg J₀ (List.ofFn jAt) (List.ofFn ws).prod.toList from
        congrArg (fun l => collapseWordAux deg J₀ l _) hjs_ofFn.symm]
      exact collapseWordAux_concat deg J₀ js.length jAt ws fun t =>
        hhom i (jAt t) (ws t) (mem_wordSupport.mp ((Fintype.mem_piFinset.mp hws) t))
    rw [hΦ_nc]
    have hpull : ∀ (m : ℕ) (idx : Fin m → Fin D₂) (P : Fin m → FreeAlgebra K (Fin k)),
        (List.ofFn fun t : Fin m =>
          if idx t ∈ J₀ then liftToCommScalars (P t)
          else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (P t))).prod =
        (∏ t ∈ Finset.univ with idx t ∉ J₀, abelianize (P t)) •
          (List.ofFn fun t : Fin m =>
            if idx t ∈ J₀ then liftToCommScalars (P t) else 1).prod := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ m ih =>
        intro idx P
        rw [List.ofFn_succ, List.prod_cons, ih (fun t => idx t.succ) (fun t => P t.succ)]
        rw [List.ofFn_succ, List.prod_cons]
        have hfilt : (Finset.univ.filter fun t : Fin (m + 1) => idx t ∉ J₀) =
            (if idx 0 ∉ J₀ then {0} else ∅) ∪
              ((Finset.univ.filter fun t : Fin m => idx t.succ ∉ J₀).map
                ⟨Fin.succ, Fin.succ_injective m⟩) := by
          ext t; cases t using Fin.cases with
          | zero => by_cases h : idx 0 ∉ J₀ <;> simp [h]
          | succ u => by_cases h : idx 0 ∉ J₀ <;> simp [h]
        have hdisj : Disjoint (if idx 0 ∉ J₀ then ({0} : Finset (Fin (m + 1))) else ∅)
            ((Finset.univ.filter fun t : Fin m => idx t.succ ∉ J₀).map
              ⟨Fin.succ, Fin.succ_injective m⟩) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          by_cases h : idx 0 ∉ J₀
          · have hx0 : x = 0 := by simpa [h] using hx1
            subst hx0; simp at hx2
          · simp [h] at hx1
        rw [hfilt, Finset.prod_union hdisj, Finset.prod_map]
        by_cases h0 : idx 0 ∈ J₀
        · simp [h0, Algebra.mul_smul_comm]
        · simp only [h0, not_false_eq_true, ↓reduceIte, Finset.prod_singleton, one_mul,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]; rfl
    rw [hpull js.length jAt (fun t => Q i (jAt t)), smul_smul, sparsifyProd_eq_smul (Q i) J₀]
    congr 1
    · have hjAt_inj : Function.Injective jAt := fun a b hab => by
        have hnd : js.Nodup := (List.nodup_finRange D₂).filter _
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
      have himg : Finset.image jAt (Finset.univ.filter fun t : Fin js.length => jAt t ∉ J₀) =
          Finset.univ.filter fun j : Fin D₂ => j ∈ J ∧ j ∉ J₀ := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht0, rfl⟩
          have hmem : jAt t ∈ js := List.getElem_mem t.2
          have hjJ : jAt t ∈ J := by simpa [js] using (List.mem_filter.mp hmem).2
          exact ⟨hjJ, ht0⟩
        · rintro ⟨hjJ, hj0⟩
          have hmem : j ∈ js := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hjJ]⟩
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨idx, hidx, rfl⟩ := hmem
          exact ⟨⟨idx, hidx⟩, hj0, rfl⟩
      have hprod_img : ∏ t ∈ Finset.univ with jAt t ∉ J₀, abelianize (Q i (jAt t)) =
          ∏ j ∈ Finset.univ with j ∈ J ∧ j ∉ J₀, abelianize (Q i j) := by
        rw [← himg, Finset.prod_image fun _ _ _ _ h => hjAt_inj h]
      rw [hprod_img, ← Finset.prod_union (by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1)]
      congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hjJ | ⟨_, hj0⟩)
        · exact fun h0 => hjJ (hsub h0)
        · exact hj0
      · intro hj0
        by_cases hjJ : j ∈ J
        · exact Or.inr ⟨hjJ, hj0⟩
        · exact Or.inl hjJ
    · have hgen : ∀ l : List (Fin D₂),
          ((l.filter fun j => decide (j ∈ J)).map fun j =>
            if j ∈ J₀ then liftToCommScalars (Q i j) else 1).prod =
          (l.map fun j => if j ∈ J₀ then liftToCommScalars (Q i j) else 1).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [List.filter_cons, List.map_cons, List.prod_cons]
          by_cases haJ : a ∈ J
          · simp [haJ, iht]
          · have ha0 : a ∉ J₀ := fun h => haJ (hsub h)
            simp [haJ, ha0, iht]
      have h1 : (List.ofFn fun t : Fin js.length =>
            if jAt t ∈ J₀ then liftToCommScalars (Q i (jAt t)) else 1) =
          js.map fun j => if j ∈ J₀ then liftToCommScalars (Q i j) else 1 :=
        List.ext_getElem (by simp) fun _ _ _ => by simp [jAt]
      have h2 : (List.ofFn fun j : Fin D₂ =>
            if j ∈ J₀ then liftToCommScalars (Q i j) else 1) =
          (List.finRange D₂).map fun j => if j ∈ J₀ then liftToCommScalars (Q i j) else 1 :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [h1, h2, hgen]
  intro h0
  have hΦ0 : Φ (∑ i : Fin s, β i • sparsifyProd (Q i) J) = 0 := by rw [h0, hΦ_zero]
  rw [hΦ_sum] at hΦ0
  have hterm : ∀ i : Fin s, Φ (β i • sparsifyProd (Q i) J) = β i • sparsifyProd (Q i) J₀ := by
    intro i
    rw [← algebraMap_smul (MvPolynomial (Fin k) K) (β i), hΦ_smul, hΦ_sp i,
      algebraMap_smul]
  rw [Finset.sum_congr rfl fun i _ => hterm i] at hΦ0
  exact hne hΦ0

/-! ### Part 2: Step-2 Product Sparsification Automaton (`main.tex:780-805`) -/

/-- Commutative variables `ζ ⊔ χ` introduced in Step 2 (`main.tex:785-788`):
`Sum.inl r` is `ζ_r` (`r ∈ Fin s`) and `Sum.inr k` is `χ_k` (`k ∈ Fin s`). -/
abbrev StepTwoVar (s : ℕ) : Type := Fin s ⊕ Fin s

/-- Coefficient ring `K[ζ ⊔ χ]` for the Step-2 substitution automaton. -/
abbrev StepTwoCoeff (K : Type*) [CommSemiring K] (s : ℕ) : Type _ :=
  MvPolynomial (StepTwoVar s) K

/-- Target algebra `K[ζ ⊔ χ]⟨ξ₀, ..., ξ_{s-1}⟩` for Step 2. -/
abbrev StepTwoAlg (K : Type*) [CommSemiring K] (s : ℕ) : Type _ :=
  FreeAlgebra (StepTwoCoeff K s) (Fin s)

/-- States of the boundary-respecting `(4s - 1)`-state Step-2 substitution automaton
(`Product_sparsification.pdf` with the `ξ₀` self-loop on `Pos` states repaired so every
`ξ_{>0} → ξ₀` descent triggers a `XiPattern` block boundary). -/
inductive StepTwoState (s : ℕ)
  | start
  | commZero (k : Fin s)
  | commPos (k : Fin s)
  | ncZero (k : Fin (s - 1))
  | ncPos (k : Fin (s - 1))
  deriving DecidableEq

/-- Equivalence showing `Fintype.card (StepTwoState s) = 4 * s - 1` (for `1 ≤ s`). -/
def stepTwoStateEquiv (s : ℕ) :
    StepTwoState s ≃ Unit ⊕ (Fin s ⊕ Fin s) ⊕ (Fin (s - 1) ⊕ Fin (s - 1)) where
  toFun
    | .start => Sum.inl ()
    | .commZero k => Sum.inr (Sum.inl (Sum.inl k))
    | .commPos k => Sum.inr (Sum.inl (Sum.inr k))
    | .ncZero k => Sum.inr (Sum.inr (Sum.inl k))
    | .ncPos k => Sum.inr (Sum.inr (Sum.inr k))
  invFun
    | Sum.inl () => .start
    | Sum.inr (Sum.inl (Sum.inl k)) => .commZero k
    | Sum.inr (Sum.inl (Sum.inr k)) => .commPos k
    | Sum.inr (Sum.inr (Sum.inl k)) => .ncZero k
    | Sum.inr (Sum.inr (Sum.inr k)) => .ncPos k
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (k | k) | (k | k) <;> rfl

instance instFintypeStepTwoState (s : ℕ) : Fintype (StepTwoState s) :=
  Fintype.ofEquiv _ (stepTwoStateEquiv s).symm

/-- Splitting a finite sum over `StepTwoState s` into its five constructor families. -/
theorem sum_stepTwoState {M : Type*} [AddCommMonoid M] {s : ℕ} (f : StepTwoState s → M) :
    ∑ t : StepTwoState s, f t =
      f .start + (∑ k : Fin s, f (.commZero k)) + (∑ k : Fin s, f (.commPos k)) +
      (∑ k : Fin (s - 1), f (.ncZero k)) + (∑ k : Fin (s - 1), f (.ncPos k)) := by
  rw [Fintype.sum_equiv (stepTwoStateEquiv s) f (f ∘ (stepTwoStateEquiv s).symm)
    (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Function.comp_apply,
    stepTwoStateEquiv, Equiv.symm_mk]
  abel

/-- Exact state count `Fintype.card (StepTwoState s) = 4 * s - 1` for `1 ≤ s`. -/
theorem card_stepTwoState {s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (StepTwoState s) = 4 * s - 1 := by
  rw [Fintype.card_congr (stepTwoStateEquiv s)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Embedding `K[ζ] →ₐ[K] K[ζ ⊔ χ]` sending `ζ_r` to `Sum.inl r`. -/
noncomputable def liftZetaCoeff {K : Type*} [CommSemiring K] {s : ℕ} :
    MvPolynomial (Fin s) K →ₐ[K] StepTwoCoeff K s :=
  MvPolynomial.rename Sum.inl

/-- `liftZetaCoeff` sends `MvPolynomial.X r` to `MvPolynomial.X (Sum.inl r)`. -/
@[simp] theorem liftZetaCoeff_X {K : Type*} [CommSemiring K] {s : ℕ} (r : Fin s) :
    liftZetaCoeff (K := K) (MvPolynomial.X r) = MvPolynomial.X (Sum.inl r) :=
  MvPolynomial.rename_X Sum.inl r

/-- `liftZetaCoeff` fixes scalar constants `MvPolynomial.C r`. -/
theorem liftZetaCoeff_C {K : Type*} [CommSemiring K] {s : ℕ} (r : K) :
    liftZetaCoeff (K := K) (s := s) (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.rename_C Sum.inl r

/-- `liftZetaCoeff` sends `MvPolynomial.monomial m c` to `monomial (m.mapDomain Sum.inl) c`. -/
theorem liftZetaCoeff_monomial {K : Type*} [CommSemiring K] {s : ℕ}
    (m : Fin s →₀ ℕ) (c : K) :
    liftZetaCoeff (K := K) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m.mapDomain Sum.inl) c :=
  MvPolynomial.rename_monomial Sum.inl m c

/-- Embedding `K[ζ]⟨ξ⟩ →ₐ[K] K[ζ ⊔ χ]⟨ξ⟩` sending `ζ_r` to `Sum.inl r` and keeping `ξ_r`. -/
noncomputable def liftZetaAlg {K : Type*} [CommSemiring K] {s : ℕ} :
    FreeAlgebra (MvPolynomial (Fin s) K) (Fin s) →ₐ[K] StepTwoAlg K s where
  toFun f :=
    ∑ w ∈ wordSupport f,
      liftZetaCoeff (FreeAlgebra.coeff w f) •
        FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) w
  map_one' := by
    classical
    have hsup : wordSupport (1 : FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) ⊆ {1} := by
      intro w hw
      rw [mem_wordSupport, FreeAlgebra.coeff_one, Finsupp.single_apply] at hw
      rw [Finset.mem_singleton]
      by_contra h; simp [Ne.symm h] at hw
    rw [Finset.sum_subset hsup fun w _ hw => by
      rw [mem_wordSupport, not_not] at hw; simp [hw], Finset.sum_singleton]
    simp [FreeAlgebra.coeff_one]
  map_mul' := by
    classical
    intro f g
    apply FreeAlgebra.ext_coeff
    intro w
    rw [map_sum]
    have hlhs : (∑ z ∈ wordSupport (f * g),
        FreeAlgebra.coeff w (liftZetaCoeff (FreeAlgebra.coeff z (f * g)) •
          FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) z)) =
        liftZetaCoeff (FreeAlgebra.coeff w (f * g)) := by
      have h1 : ∀ z ∈ wordSupport (f * g),
          FreeAlgebra.coeff w (liftZetaCoeff (FreeAlgebra.coeff z (f * g)) •
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) z) =
          if z = w then liftZetaCoeff (FreeAlgebra.coeff z (f * g)) else 0 := by
        intro z _
        rw [map_smul, FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite,
          mul_one, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      split_ifs with hw
      · rfl
      · rw [mem_wordSupport, not_not] at hw; rw [hw, map_zero]
    rw [hlhs, FreeAlgebra.coeff_mul, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul, map_sum]
    have hrhs : ∀ u ∈ wordSupport f, ∀ v ∈ wordSupport g,
        FreeAlgebra.coeff w (liftZetaCoeff (FreeAlgebra.coeff u f * FreeAlgebra.coeff v g) •
          FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (u * v)) =
        if u * v = w then liftZetaCoeff (FreeAlgebra.coeff u f * FreeAlgebra.coeff v g)
        else 0 := by
      intro u _ v _
      rw [map_smul, FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite,
        mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hrhs u hu v hv]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    have hzero_out : ∀ i ∈ Finset.range (w.toList.length + 1),
        (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i)) ∉
          (wordSupport f ×ˢ wordSupport g).filter (fun p => p.1 * p.2 = w) →
        liftZetaCoeff (FreeAlgebra.coeff (FreeMonoid.ofList (w.toList.take i)) f *
          FreeAlgebra.coeff (FreeMonoid.ofList (w.toList.drop i)) g) = 0 := by
      intro i _ hnot
      have hmul : FreeMonoid.ofList (w.toList.take i) *
          FreeMonoid.ofList (w.toList.drop i) = w := by
        rw [← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList]
      simp only [Finset.mem_filter, Finset.mem_product, mem_wordSupport, hmul,
        and_true] at hnot
      by_cases hx0 : FreeAlgebra.coeff (FreeMonoid.ofList (w.toList.take i)) f = 0
      · rw [hx0, zero_mul, map_zero]
      · have hy0 : FreeAlgebra.coeff (FreeMonoid.ofList (w.toList.drop i)) g = 0 := by
          by_contra hy; exact hnot ⟨hx0, hy⟩
        rw [hy0, mul_zero, map_zero]
    rw [← Finset.sum_filter_of_ne fun i hi hne => by
      by_contra hnot; exact hne (hzero_out i hi hnot)]
    refine Finset.sum_bij (fun i _ =>
        (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i)))
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 : i₁ ≤ w.toList.length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1)
        have h2 : i₂ ≤ w.toList.length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1)
        have hlen := congrArg (fun p : FreeMonoid (Fin s) × FreeMonoid (Fin s) =>
          p.1.toList.length) heq
        simpa [Nat.min_eq_left h1, Nat.min_eq_left h2] using hlen)
      (fun p hp => by
        obtain ⟨hmem, hmul⟩ := Finset.mem_filter.mp hp
        have hlen : p.1.toList.length ≤ w.toList.length := by
          rw [← hmul, FreeMonoid.toList_mul, List.length_append]; omega
        have htake : FreeMonoid.ofList (w.toList.take p.1.toList.length) = p.1 := by
          rw [← hmul, FreeMonoid.toList_mul, List.take_left, FreeMonoid.ofList_toList]
        have hdrop : FreeMonoid.ofList (w.toList.drop p.1.toList.length) = p.2 := by
          rw [← hmul, FreeMonoid.toList_mul, List.drop_left, FreeMonoid.ofList_toList]
        refine ⟨p.1.toList.length, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), by rwa [htake, hdrop]⟩,
          Prod.ext htake hdrop⟩)
      (fun _ _ => rfl)
  map_zero' := by
    have hempty : wordSupport (0 : FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) = ∅ := by
      ext w; simp [mem_wordSupport]
    simp [hempty]
  map_add' := by
    classical
    intro f g
    have hsup : wordSupport (f + g) ⊆ wordSupport f ∪ wordSupport g := by
      intro w hw
      rw [mem_wordSupport, map_add] at hw
      rw [Finset.mem_union, mem_wordSupport, mem_wordSupport]
      by_contra h; push Not at h; exact hw (by rw [h.1, h.2, add_zero])
    have hexp : ∀ (u : Finset (FreeMonoid (Fin s)))
        (h : FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)), wordSupport h ⊆ u →
        (∑ w ∈ wordSupport h, liftZetaCoeff (FreeAlgebra.coeff w h) •
          FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) w) =
        ∑ w ∈ u, liftZetaCoeff (FreeAlgebra.coeff w h) •
          FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) w := fun u h hsub =>
      Finset.sum_subset hsub fun w _ hw => by rw [mem_wordSupport, not_not] at hw; simp [hw]
    rw [hexp (wordSupport f ∪ wordSupport g) (f + g) hsup,
      hexp (wordSupport f ∪ wordSupport g) f Finset.subset_union_left,
      hexp (wordSupport f ∪ wordSupport g) g Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by rw [map_add, map_add, add_smul]
  commutes' := by
    classical
    intro r
    have h1 : algebraMap K (FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) r =
        (MvPolynomial.C (σ := Fin s) r) • (1 : FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) := by
      rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul (MvPolynomial (Fin s) K)]; rfl
    have hsup : wordSupport (algebraMap K (FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) r) ⊆
        {1} := by
      intro w hw
      rw [mem_wordSupport, h1, map_smul, FreeAlgebra.coeff_one, smul_eq_mul, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero] at hw
      rw [Finset.mem_singleton]
      by_contra h; simp [Ne.symm h] at hw
    rw [Finset.sum_subset hsup fun w _ hw => by
      rw [mem_wordSupport, not_not] at hw; simp [hw], Finset.sum_singleton]
    rw [h1, map_smul, FreeAlgebra.coeff_one, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      map_one, liftZetaCoeff_C, Algebra.algebraMap_eq_smul_one,
      ← algebraMap_smul (StepTwoCoeff K s)]
    rfl

/-- Coefficient extraction for `liftZetaAlg`: `coeff w (liftZetaAlg f)` equals
`liftZetaCoeff (coeff w f)`. -/
theorem coeff_liftZetaAlg {K : Type*} [CommSemiring K] {s : ℕ}
    (w : FreeMonoid (Fin s)) (f : FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) :
    FreeAlgebra.coeff w (liftZetaAlg f) = liftZetaCoeff (FreeAlgebra.coeff w f) := by
  classical
  change FreeAlgebra.coeff w (∑ z ∈ wordSupport f,
      liftZetaCoeff (FreeAlgebra.coeff z f) •
        FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) z) = _
  rw [map_sum]
  have hterm : ∀ z ∈ wordSupport f,
      FreeAlgebra.coeff w (liftZetaCoeff (FreeAlgebra.coeff z f) •
        FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) z) =
      if z = w then liftZetaCoeff (FreeAlgebra.coeff z f) else 0 := by
    intro z _
    rw [map_smul, FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite,
      mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hw
  · rfl
  · rw [mem_wordSupport, not_not] at hw; rw [hw, map_zero]

/-- `liftZetaAlg` on scalar multiples from `MvPolynomial (Fin s) K`. -/
theorem liftZetaAlg_smul {K : Type*} [CommSemiring K] {s : ℕ}
    (p : MvPolynomial (Fin s) K) (f : FreeAlgebra (MvPolynomial (Fin s) K) (Fin s)) :
    liftZetaAlg (p • f) = liftZetaCoeff p • liftZetaAlg f := by
  apply FreeAlgebra.ext_coeff
  intro w
  rw [coeff_liftZetaAlg, LinearMap.map_smul, smul_eq_mul, map_mul, LinearMap.map_smul,
    smul_eq_mul, coeff_liftZetaAlg]

/-- `liftZetaAlg` preserves word monomials. -/
theorem liftZetaAlg_monomial {K : Type*} [CommSemiring K] {s : ℕ} (w : FreeMonoid (Fin s)) :
    liftZetaAlg (FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin s) K)) w) =
      FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) w := by
  apply FreeAlgebra.ext_coeff
  intro u
  classical
  rw [coeff_liftZetaAlg, FreeAlgebra.coeff_lift_ι, FreeAlgebra.coeff_lift_ι,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- `liftZetaAlg` maps `algebraMap (MvPolynomial (Fin s) K) _ p` to `liftZetaCoeff p • 1`. -/
theorem liftZetaAlg_algebraMap {K : Type*} [CommSemiring K] {s : ℕ}
    (p : MvPolynomial (Fin s) K) :
    liftZetaAlg (algebraMap (MvPolynomial (Fin s) K) _ p) =
      liftZetaCoeff p • (1 : StepTwoAlg K s) := by
  rw [Algebra.algebraMap_eq_smul_one, liftZetaAlg_smul, map_one]

/-- The gap-counter exponent vector `χ_J` (`main.tex:790`) for a subset `J ⊆ Fin D₂` of size
`s - 1` (writing `J = {j₀ < ⋯ < j_{s-2}}`,
`χ_0^{j₀} χ_1^{j₁ - j₀ - 1} ⋯ χ_{s-1}^{D₂ - 1 - j_{s-2}}`). -/
noncomputable def chiExp {s D₂ : ℕ} (J : Finset (Fin D₂)) (hcard : #J = s - 1) : Fin s → ℕ :=
  let ord : Fin (s - 1) → Fin D₂ := fun r =>
    (J.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
  fun k =>
    if hk : k.1 < s - 1 then
      if hk0 : k.1 = 0 then
        (ord ⟨0, by omega⟩).1
      else
        (ord ⟨k.1, hk⟩).1 - (ord ⟨k.1 - 1, by omega⟩).1 - 1
    else
      if hpos : 0 < s - 1 then
        D₂ - 1 - (ord ⟨s - 2, by omega⟩).1
      else
        D₂

/-- The `χ`-monomial `χ_J ∈ K[ζ ⊔ χ]` (`main.tex:790`). -/
noncomputable def chiMonomial (K : Type*) [CommSemiring K] {s D₂ : ℕ}
    (J : Finset (Fin D₂)) (hcard : #J = s - 1) : StepTwoCoeff K s :=
  ∏ k : Fin s, (MvPolynomial.X (Sum.inr k)) ^ (chiExp J hcard k)

/-- Explicit product formula for `chiMonomial`. -/
theorem chiMonomial_eq (K : Type*) [CommSemiring K] {s D₂ : ℕ}
    (J : Finset (Fin D₂)) (hcard : #J = s - 1) :
    chiMonomial K J hcard =
      ∏ k : Fin s, (MvPolynomial.X (Sum.inr k)) ^ (chiExp J hcard k) := by
  rw [chiMonomial]

/-- Distinct `(s - 1)`-element subsets `J₁, J₂ ⊆ Fin D₂` (`2 ≤ s`) have distinct `chiExp` vectors
(`main.tex:804-805`). -/
theorem chiExp_injective {s D₂ : ℕ} (hs : 2 ≤ s)
    {J₁ J₂ : Finset (Fin D₂)} (h₁ : #J₁ = s - 1) (h₂ : #J₂ = s - 1)
    (heq : chiExp J₁ h₁ = chiExp J₂ h₂) : J₁ = J₂ := by
  let ord₁ : Fin (s - 1) → Fin D₂ := fun r =>
    (J₁.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, h₁]; exact r.2)
  let ord₂ : Fin (s - 1) → Fin D₂ := fun r =>
    (J₂.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, h₂]; exact r.2)
  have hstrict : ∀ (J : Finset (Fin D₂)) (hc : #J = s - 1) (r₁ r₂ : Fin (s - 1)),
      r₁ < r₂ →
      ((J.sort (· ≤ ·))[r₁.1]'(by rw [Finset.length_sort, hc]; exact r₁.2)).1 <
      ((J.sort (· ≤ ·))[r₂.1]'(by rw [Finset.length_sort, hc]; exact r₂.2)).1 := by
    intro J hc r₁ r₂ hlt
    have hle : (J.sort (· ≤ ·))[r₁.1]'(by rw [Finset.length_sort, hc]; exact r₁.2) ≤
        (J.sort (· ≤ ·))[r₂.1]'(by rw [Finset.length_sort, hc]; exact r₂.2) :=
      List.pairwise_iff_getElem.mp (J.pairwise_sort (· ≤ ·)) r₁.1 r₂.1
        (by rw [Finset.length_sort, hc]; exact r₁.2)
        (by rw [Finset.length_sort, hc]; exact r₂.2) hlt
    have hne : (J.sort (· ≤ ·))[r₁.1]'(by rw [Finset.length_sort, hc]; exact r₁.2) ≠
        (J.sort (· ≤ ·))[r₂.1]'(by rw [Finset.length_sort, hc]; exact r₂.2) := fun h =>
      Nat.ne_of_lt hlt ((List.Nodup.getElem_inj_iff (J.sort_nodup (· ≤ ·))).mp h)
    exact Fin.lt_def.mp (lt_of_le_of_ne hle hne)
  have hord_eq : ∀ (r : ℕ) (hr : r < s - 1), (ord₁ ⟨r, hr⟩).1 = (ord₂ ⟨r, hr⟩).1 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h0 := congrFun heq ⟨0, by omega⟩
      simp only [chiExp, hr, ↓reduceDIte] at h0
      exact h0
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hk := congrFun heq ⟨r + 1, by omega⟩
      simp only [chiExp, hr, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hk
      have hlt₁ := hstrict J₁ h₁ ⟨r, by omega⟩ ⟨r + 1, hr⟩ (Fin.lt_def.mpr (by dsimp; omega))
      have hlt₂ := hstrict J₂ h₂ ⟨r, by omega⟩ ⟨r + 1, hr⟩ (Fin.lt_def.mpr (by dsimp; omega))
      dsimp only [ord₁, ord₂] at hprev hk hlt₁ hlt₂ ⊢
      omega
  have hsort_eq : J₁.sort (· ≤ ·) = J₂.sort (· ≤ ·) := by
    refine List.ext_getElem (by rw [Finset.length_sort, Finset.length_sort, h₁, h₂])
      fun i hi1 _ => ?_
    have hi : i < s - 1 := by rw [Finset.length_sort, h₁] at hi1; exact hi1
    exact Fin.ext (hord_eq i hi)
  ext x
  rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), hsort_eq]

/-- The boundary-respecting `(4s - 1)`-state Step-2 substitution automaton (`3 ≤ s`,
`Product_sparsification.pdf` with `Pos`-state self-loops restricted to `r.1 > 0`). -/
noncomputable def stepTwoAutomaton (K : Type*) [CommSemiring K] (s : ℕ) (hs : 3 ≤ s) :
    SubstitutionNFA (StepTwoState s) (Fin s) (StepTwoAlg K s) where
  mat r := Matrix.of fun p q =>
    if r.1 = 0 then
      match p, q with
      | .start, .commZero k =>
        if k.1 = 0 then
          ((MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inl r) : StepTwoCoeff K s)) •
            (1 : StepTwoAlg K s)
        else 0
      | .start, .ncZero k =>
        if k.1 = 0 then FreeAlgebra.ι (StepTwoCoeff K s) r else 0
      | .commZero k, .commZero k' =>
        if k' = k then (MvPolynomial.X (Sum.inl r) : StepTwoCoeff K s) • (1 : StepTwoAlg K s)
        else 0
      | .commPos k, .commZero k' =>
        if k' = k then
          ((MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inl r) : StepTwoCoeff K s)) •
            (1 : StepTwoAlg K s)
        else 0
      | .commPos k, .ncZero k' =>
        if k'.1 = k.1 then FreeAlgebra.ι (StepTwoCoeff K s) r else 0
      | .ncZero k, .ncZero k' =>
        if k' = k then FreeAlgebra.ι (StepTwoCoeff K s) r else 0
      | .ncPos k, .commZero k' =>
        if k'.1 = k.1 + 1 then
          ((MvPolynomial.X (Sum.inr k') * MvPolynomial.X (Sum.inl r) : StepTwoCoeff K s)) •
            (1 : StepTwoAlg K s)
        else 0
      | .ncPos k, .ncZero k' =>
        if k'.1 = k.1 + 1 then FreeAlgebra.ι (StepTwoCoeff K s) r else 0
      | _, _ => 0
    else
      match p, q with
      | .commZero k, .commPos k' =>
        if k' = k then (MvPolynomial.X (Sum.inl r) : StepTwoCoeff K s) • (1 : StepTwoAlg K s)
        else 0
      | .commPos k, .commPos k' =>
        if k' = k then (MvPolynomial.X (Sum.inl r) : StepTwoCoeff K s) • (1 : StepTwoAlg K s)
        else 0
      | .ncZero k, .ncPos k' =>
        if k' = k then FreeAlgebra.ι (StepTwoCoeff K s) r else 0
      | .ncPos k, .ncPos k' =>
        if k' = k then FreeAlgebra.ι (StepTwoCoeff K s) r else 0
      | _, _ => 0
  start := .start
  accept := {.ncPos ⟨s - 2, by omega⟩, .commPos ⟨s - 1, by omega⟩}

/-- Start state of `stepTwoAutomaton` is `.start`. -/
@[simp] theorem stepTwoAutomaton_start (K : Type*) [CommSemiring K] (s : ℕ) (hs : 3 ≤ s) :
    (stepTwoAutomaton K s hs).start = .start := by
  rw [stepTwoAutomaton]

/-- Accepting states of `stepTwoAutomaton` are `{.ncPos (s - 2), .commPos (s - 1)}`. -/
@[simp] theorem stepTwoAutomaton_accept (K : Type*) [CommSemiring K] (s : ℕ) (hs : 3 ≤ s) :
    (stepTwoAutomaton K s hs).accept =
      {.ncPos ⟨s - 2, by omega⟩, .commPos ⟨s - 1, by omega⟩} := by
  rw [stepTwoAutomaton]

/-- Action of `stepTwoAutomaton` on a positive-letter list `u` (all `r.1 > 0`, nonempty) from
`commZero k` or `ncZero k`: moves deterministically to `commPos k` / `ncPos k`. -/
private theorem stepTwoAutomaton_evalWord_posTail {K : Type*} [CommSemiring K] {s : ℕ}
    (hs : 3 ≤ s) (u : List (Fin s)) (hne : u ≠ []) (hpos : ∀ r ∈ u, 0 < r.1) :
    (∀ (k : Fin s) (q : StepTwoState s),
      (stepTwoAutomaton K s hs).evalWord (FreeMonoid.ofList u) (.commZero k) q =
        if q = .commPos k then
          liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofList u) :
            FreeAlgebra K (Fin s))) • 1
        else 0) ∧
    (∀ (k : Fin (s - 1)) (q : StepTwoState s),
      (stepTwoAutomaton K s hs).evalWord (FreeMonoid.ofList u) (.ncZero k) q =
        if q = .ncPos k then
          FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (FreeMonoid.ofList u)
        else 0) := by
  have hfromPos : ∀ (v : List (Fin s)), (∀ r ∈ v, 0 < r.1) →
      (∀ (k : Fin s) (q : StepTwoState s),
        (stepTwoAutomaton K s hs).evalWord (FreeMonoid.ofList v) (.commPos k) q =
          if q = .commPos k then
            liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofList v) :
              FreeAlgebra K (Fin s))) • 1
          else 0) ∧
      (∀ (k : Fin (s - 1)) (q : StepTwoState s),
        (stepTwoAutomaton K s hs).evalWord (FreeMonoid.ofList v) (.ncPos k) q =
          if q = .ncPos k then
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (FreeMonoid.ofList v)
          else 0) := by
    intro v
    induction v with
    | nil =>
      intro _
      constructor <;> intro k q
      · rw [FreeMonoid.ofList_nil, SubstitutionNFA.evalWord_one, Matrix.one_apply]
        simp only [map_one, one_smul]
        exact if_congr eq_comm rfl rfl
      · rw [FreeMonoid.ofList_nil, SubstitutionNFA.evalWord_one, Matrix.one_apply]
        simp only [map_one]
        exact if_congr eq_comm rfl rfl
    | cons a vs ih =>
      intro hv
      have ha : a.1 ≠ 0 := Nat.ne_of_gt (hv a (by simp))
      have hvs := ih fun r hr => hv r (List.mem_cons_of_mem a hr)
      constructor
      · intro k q
        rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
          Matrix.mul_apply]
        have hmat : ∀ t : StepTwoState s,
            (stepTwoAutomaton K s hs).mat a (.commPos k) t =
              if t = .commPos k then
                (MvPolynomial.X (Sum.inl a) : StepTwoCoeff K s) • (1 : StepTwoAlg K s)
              else 0 := by
          intro t; cases t <;> simp [stepTwoAutomaton, ha]
        simp_rw [hmat, ite_mul, zero_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hvs.1 k q]
        split_ifs with hq
        · simp only [map_mul, FreeMonoid.lift_eval_of, abelianize_ι, smul_mul_smul_comm, mul_one,
            liftZetaCoeff_X]
        · rw [mul_zero]
      · intro k q
        rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
          Matrix.mul_apply]
        have hmat : ∀ t : StepTwoState s,
            (stepTwoAutomaton K s hs).mat a (.ncPos k) t =
              if t = .ncPos k then FreeAlgebra.ι (StepTwoCoeff K s) a else 0 := by
          intro t; cases t <;> simp [stepTwoAutomaton, ha]
        simp_rw [hmat, ite_mul, zero_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hvs.2 k q]
        split_ifs with hq
        · simp only [map_mul, FreeMonoid.lift_eval_of]
        · rw [mul_zero]
  cases u with
  | nil => exact (hne rfl).elim
  | cons a vs =>
    have ha : a.1 ≠ 0 := Nat.ne_of_gt (hpos a (by simp))
    have hvs := hfromPos vs fun r hr => hpos r (List.mem_cons_of_mem a hr)
    constructor
    · intro k q
      rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
        Matrix.mul_apply]
      have hmat : ∀ t : StepTwoState s,
          (stepTwoAutomaton K s hs).mat a (.commZero k) t =
            if t = .commPos k then
              (MvPolynomial.X (Sum.inl a) : StepTwoCoeff K s) • (1 : StepTwoAlg K s)
            else 0 := by
        intro t; cases t <;> simp [stepTwoAutomaton, ha]
      simp_rw [hmat, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hvs.1 k q]
      split_ifs with hq
      · simp only [map_mul, FreeMonoid.lift_eval_of, abelianize_ι, smul_mul_smul_comm, mul_one,
          liftZetaCoeff_X]
      · rw [mul_zero]
    · intro k q
      rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
        Matrix.mul_apply]
      have hmat : ∀ t : StepTwoState s,
          (stepTwoAutomaton K s hs).mat a (.ncZero k) t =
            if t = .ncPos k then FreeAlgebra.ι (StepTwoCoeff K s) a else 0 := by
        intro t; cases t <;> simp [stepTwoAutomaton, ha]
      simp_rw [hmat, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hvs.2 k q]
      split_ifs with hq
      · simp only [map_mul, FreeMonoid.lift_eval_of]
      · rw [mul_zero]

/-- Exact block-transfer matrix of `stepTwoAutomaton` on any single `XiPattern` `pat` (`3 ≤ s`). -/
theorem stepTwoAutomaton_evalWord_xiPattern {K : Type*} [CommSemiring K] {s : ℕ}
    (hs : 3 ≤ s) (pat : XiPattern s) :
    let wC : StepTwoCoeff K s :=
      liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pat.toWord :
        FreeAlgebra K (Fin s)))
    let wNC : StepTwoAlg K s := FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) pat.toWord
    (∀ q : StepTwoState s,
      (stepTwoAutomaton K s hs).evalWord pat.toWord .start q =
        if q = .commPos ⟨0, by omega⟩ then (MvPolynomial.X (Sum.inr ⟨0, by omega⟩) * wC) • 1
        else if q = .ncPos ⟨0, by omega⟩ then wNC else 0) ∧
    (∀ (k : Fin s) (q : StepTwoState s),
      (stepTwoAutomaton K s hs).evalWord pat.toWord (.commPos k) q =
        if q = .commPos k then (MvPolynomial.X (Sum.inr k) * wC) • 1
        else if hk : k.1 < s - 1 then
          if q = .ncPos ⟨k.1, hk⟩ then wNC else 0
        else 0) ∧
    (∀ (k : Fin (s - 1)) (q : StepTwoState s),
      (stepTwoAutomaton K s hs).evalWord pat.toWord (.ncPos k) q =
        if q = .commPos ⟨k.1 + 1, by omega⟩ then
          (MvPolynomial.X (Sum.inr ⟨k.1 + 1, by omega⟩) * wC) • 1
        else if hk : k.1 + 1 < s - 1 then
          if q = .ncPos ⟨k.1 + 1, hk⟩ then wNC else 0
        else 0) := by
  dsimp only
  let z0 : Fin s := ⟨0, by omega⟩
  have h0_pos : 0 < pat.exp z0 := pat.pos_init z0 (by dsimp [z0]; omega)
  have h1_pos : 0 < pat.exp ⟨1, by omega⟩ := pat.pos_init ⟨1, by omega⟩ (by dsimp; omega)
  let tailW : FreeMonoid (Fin s) :=
    ((List.finRange s).tail.map fun r => (FreeMonoid.of r) ^ (pat.exp r)).prod
  have hfr_gen : ∀ (k : ℕ) (hk : 0 < k),
      List.finRange k = ⟨0, hk⟩ :: (List.finRange k).tail := by
    intro k hk
    cases k with
    | zero => omega
    | succ m => simp [List.finRange_succ]
  have hfr_tail_pos : ∀ (k : ℕ) (x : Fin k), x ∈ (List.finRange k).tail → 0 < x.1 := by
    intro k x hx
    cases k with
    | zero => exact x.elim0
    | succ m =>
      rw [List.finRange_succ, List.tail_cons, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simp
  have hfr_tail_one : ∀ (k : ℕ) (hk : 2 ≤ k), (⟨1, by omega⟩ : Fin k) ∈ (List.finRange k).tail := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      rw [List.finRange_succ, List.tail_cons, List.mem_map]
      exact ⟨⟨0, by omega⟩, List.mem_finRange _, by ext; simp⟩
  have hpat_split :
      pat.toWord = FreeMonoid.of z0 * ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) := by
    rw [XiPattern.toWord_eq, orderedWord_eq_prod]
    have hofFn : List.ofFn (fun r : Fin s => (FreeMonoid.of r) ^ (pat.exp r)) =
        (List.finRange s).map (fun r : Fin s => (FreeMonoid.of r) ^ (pat.exp r)) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [hofFn]
    conv_lhs => rw [hfr_gen s (by omega)]
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ← pow_succ']
    have : pat.exp z0 - 1 + 1 = pat.exp z0 := by omega
    rw [this]
  have htail_pos : ∀ r ∈ tailW.toList, 0 < r.1 := by
    have hpow_list : ∀ (r : Fin s) (m : ℕ),
        ((FreeMonoid.of r) ^ m).toList = List.replicate m r := by
      intro r m; induction m with | zero => simp | succ m ih =>
        rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
    have hgen : ∀ l : List (Fin s), (∀ x ∈ l, 0 < x.1) →
        ∀ r ∈ ((l.map fun x => (FreeMonoid.of x) ^ (pat.exp x)).prod).toList, 0 < r.1 := by
      intro l hl
      induction l with
      | nil => intro r hr; simp at hr
      | cons a t iht =>
        intro r hr
        rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, hpow_list, List.mem_append,
          List.mem_replicate] at hr
        rcases hr with ⟨_, rfl⟩ | hmem
        · exact hl r (by simp)
        · exact iht (fun x hx => hl x (List.mem_cons_of_mem a hx)) r hmem
    exact hgen (List.finRange s).tail (fun x hx => hfr_tail_pos s x hx)
  have htail_ne : tailW.toList ≠ [] := by
    have h1_in_tail : (⟨1, by omega⟩ : Fin s) ∈ (List.finRange s).tail :=
      hfr_tail_one s (by omega)
    have hmem_l : ∀ l : List (Fin s), (⟨1, by omega⟩ : Fin s) ∈ l →
        (⟨1, by omega⟩ : Fin s) ∈
          ((l.map fun x => (FreeMonoid.of x) ^ (pat.exp x)).prod).toList := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a t iht =>
        rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, List.mem_append]
        rcases List.mem_cons.mp hl with rfl | ht
        · left
          have hpow_l :
              ((FreeMonoid.of (⟨1, by omega⟩ : Fin s)) ^ (pat.exp ⟨1, by omega⟩)).toList =
                List.replicate (pat.exp ⟨1, by omega⟩) ⟨1, by omega⟩ := by
            clear h1_in_tail iht hl
            generalize pat.exp ⟨1, by omega⟩ = m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
              rfl
          rw [hpow_l, List.mem_replicate]; exact ⟨by omega, rfl⟩
        · exact Or.inr (iht ht)
    intro h0
    have := hmem_l (List.finRange s).tail h1_in_tail
    rw [show ((List.finRange s).tail.map fun x => (FreeMonoid.of x) ^ (pat.exp x)).prod =
        tailW from rfl, h0] at this
    simp at this
  have hzero_run : ∀ (m : ℕ),
      (∀ (k : Fin s) (q : StepTwoState s),
        (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ m) (.commZero k) q =
          if q = .commZero k then
            liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) ((FreeMonoid.of z0) ^ m) :
              FreeAlgebra K (Fin s))) • 1
          else 0) ∧
      (∀ (k : Fin (s - 1)) (q : StepTwoState s),
        (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ m) (.ncZero k) q =
          if q = .ncZero k then
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) ((FreeMonoid.of z0) ^ m)
          else 0) := by
    intro m
    induction m with
    | zero =>
      constructor <;> intro k q
      · rw [pow_zero, SubstitutionNFA.evalWord_one, Matrix.one_apply]
        simp only [map_one, one_smul]; exact if_congr eq_comm rfl rfl
      · rw [pow_zero, SubstitutionNFA.evalWord_one, Matrix.one_apply]
        simp only [map_one]; exact if_congr eq_comm rfl rfl
    | succ m ih =>
      constructor
      · intro k q
        rw [pow_succ', SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of, Matrix.mul_apply]
        have hmat : ∀ t : StepTwoState s,
            (stepTwoAutomaton K s hs).mat z0 (.commZero k) t =
              if t = .commZero k then
                (MvPolynomial.X (Sum.inl z0) : StepTwoCoeff K s) • (1 : StepTwoAlg K s)
              else 0 := by
          intro t; cases t <;> simp [stepTwoAutomaton, z0]
        simp_rw [hmat, ite_mul, zero_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih.1 k q]
        split_ifs
        · simp only [map_mul, FreeMonoid.lift_eval_of, abelianize_ι, smul_mul_smul_comm, mul_one,
            liftZetaCoeff_X]
        · rw [mul_zero]
      · intro k q
        rw [pow_succ', SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of, Matrix.mul_apply]
        have hmat : ∀ t : StepTwoState s,
            (stepTwoAutomaton K s hs).mat z0 (.ncZero k) t =
              if t = .ncZero k then FreeAlgebra.ι (StepTwoCoeff K s) z0 else 0 := by
          intro t; cases t <;> simp [stepTwoAutomaton, z0]
        simp_rw [hmat, ite_mul, zero_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih.2 k q]
        split_ifs
        · simp only [map_mul, FreeMonoid.lift_eval_of]
        · rw [mul_zero]
  have hmid :
      (∀ (k : Fin s) (q : StepTwoState s),
        (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW)
            (.commZero k) q =
          if q = .commPos k then
            liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
              ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) : FreeAlgebra K (Fin s))) • 1
          else 0) ∧
      (∀ (k : Fin (s - 1)) (q : StepTwoState s),
        (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW)
            (.ncZero k) q =
          if q = .ncPos k then
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s))
              ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW)
          else 0) := by
    have hpt := stepTwoAutomaton_evalWord_posTail (K := K) hs tailW.toList htail_ne htail_pos
    have hzr := hzero_run (pat.exp z0 - 1)
    constructor
    · intro k q
      rw [SubstitutionNFA.evalWord_mul, Matrix.mul_apply]
      simp_rw [hzr.1 k, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp := hpt.1 k q
      rw [FreeMonoid.ofList_toList] at hp
      rw [hp]
      split_ifs
      · simp only [map_mul, smul_mul_smul_comm, mul_one]
      · rw [mul_zero]
    · intro k q
      rw [SubstitutionNFA.evalWord_mul, Matrix.mul_apply]
      simp_rw [hzr.2 k, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp := hpt.2 k q
      rw [FreeMonoid.ofList_toList] at hp
      rw [hp]
      split_ifs
      · simp only [map_mul]
      · rw [mul_zero]
  have hcombine_comm : ∀ (k : Fin s),
      ((MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inl z0) : StepTwoCoeff K s) •
          (1 : StepTwoAlg K s)) *
        (liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
          ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) : FreeAlgebra K (Fin s))) • 1) =
      (MvPolynomial.X (Sum.inr k) *
        liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pat.toWord :
          FreeAlgebra K (Fin s)))) • (1 : StepTwoAlg K s) := by
    intro k
    rw [smul_mul_smul_comm, mul_one, mul_assoc]
    congr 2
    conv_rhs => rw [hpat_split]
    simp only [map_mul, FreeMonoid.lift_eval_of, abelianize_ι, liftZetaCoeff_X]
  have hcombine_nc :
      FreeAlgebra.ι (StepTwoCoeff K s) z0 *
        FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s))
          ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) =
      FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) pat.toWord := by
    conv_rhs => rw [hpat_split]
    simp only [map_mul, FreeMonoid.lift_eval_of]
  refine ⟨?_, ?_, ?_⟩
  · intro q
    conv_lhs => rw [hpat_split]
    rw [SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of, Matrix.mul_apply]
    have hmat : ∀ t : StepTwoState s,
        (stepTwoAutomaton K s hs).mat z0 .start t =
          (if t = .commZero ⟨0, by omega⟩ then
            ((MvPolynomial.X (Sum.inr ⟨0, by omega⟩) * MvPolynomial.X (Sum.inl z0) :
              StepTwoCoeff K s)) • (1 : StepTwoAlg K s) else 0) +
          (if t = .ncZero ⟨0, by omega⟩ then FreeAlgebra.ι (StepTwoCoeff K s) z0 else 0) := by
      intro t
      cases t with
      | commZero k =>
        by_cases hk : k.1 = 0
        · have hke : k = ⟨0, by omega⟩ := Fin.ext hk
          rw [hke]; simp [stepTwoAutomaton, z0]
        · have hne : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
          simp [stepTwoAutomaton, z0, hk, hne]
      | _ => simp [stepTwoAutomaton, z0, Fin.ext_iff]
    simp_rw [hmat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmid.1, hmid.2,
      mul_ite, mul_zero, hcombine_comm, hcombine_nc]
    by_cases h1 : q = .commPos ⟨0, by omega⟩
    · subst h1; simp
    · by_cases h2 : q = .ncPos ⟨0, by omega⟩
      · subst h2; simp
      · simp [h1, h2]
  · intro k q
    conv_lhs => rw [hpat_split]
    rw [SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of, Matrix.mul_apply]
    have hmat : ∀ t : StepTwoState s,
        (stepTwoAutomaton K s hs).mat z0 (.commPos k) t =
          (if t = .commZero k then
            ((MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inl z0) :
              StepTwoCoeff K s)) • (1 : StepTwoAlg K s) else 0) +
          (if hk : k.1 < s - 1 then
            if t = .ncZero ⟨k.1, hk⟩ then FreeAlgebra.ι (StepTwoCoeff K s) z0 else 0
          else 0) := by
      intro t
      cases t with
      | ncZero k' =>
        by_cases hk : k.1 < s - 1
        · simp [stepTwoAutomaton, z0, hk, Fin.ext_iff]
        · have hne : k'.1 ≠ k.1 := by omega
          simp [stepTwoAutomaton, z0, hk, hne]
      | _ => simp [stepTwoAutomaton, z0]
    simp_rw [hmat, add_mul, Finset.sum_add_distrib]
    have hsum1 : ∑ x : StepTwoState s,
        (if x = .commZero k then
          ((MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inl z0) :
            StepTwoCoeff K s)) • (1 : StepTwoAlg K s) else 0) *
          (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) x q =
        if q = .commPos k then
          (MvPolynomial.X (Sum.inr k) *
            liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pat.toWord :
              FreeAlgebra K (Fin s)))) • 1
        else 0 := by
      simp_rw [ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmid.1, mul_ite, mul_zero,
        hcombine_comm]
    have hsum2 : ∑ x : StepTwoState s,
        (if hk : k.1 < s - 1 then
          if x = .ncZero ⟨k.1, hk⟩ then FreeAlgebra.ι (StepTwoCoeff K s) z0 else 0
        else 0) *
          (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) x q =
        if hk : k.1 < s - 1 then
          if q = .ncPos ⟨k.1, hk⟩ then
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) pat.toWord
          else 0
        else 0 := by
      by_cases hk : k.1 < s - 1
      · simp only [hk, ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hmid.2, mul_ite, mul_zero, hcombine_nc]
      · simp [hk]
    rw [hsum1, hsum2]
    by_cases h1 : q = .commPos k
    · subst h1
      by_cases hk : k.1 < s - 1 <;> simp [hk]
    · simp [h1]
  · intro k q
    conv_lhs => rw [hpat_split]
    rw [SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of, Matrix.mul_apply]
    have hmat : ∀ t : StepTwoState s,
        (stepTwoAutomaton K s hs).mat z0 (.ncPos k) t =
          (if t = .commZero ⟨k.1 + 1, by omega⟩ then
            ((MvPolynomial.X (Sum.inr ⟨k.1 + 1, by omega⟩) * MvPolynomial.X (Sum.inl z0) :
              StepTwoCoeff K s)) • (1 : StepTwoAlg K s)
          else 0) +
          (if hk : k.1 + 1 < s - 1 then
            if t = .ncZero ⟨k.1 + 1, hk⟩ then FreeAlgebra.ι (StepTwoCoeff K s) z0 else 0
          else 0) := by
      intro t
      cases t with
      | commZero k' =>
        by_cases hk' : k'.1 = k.1 + 1
        · have hke : k' = ⟨k.1 + 1, by omega⟩ := Fin.ext hk'
          rw [hke]; simp [stepTwoAutomaton, z0]
        · have hne : k' ≠ ⟨k.1 + 1, by omega⟩ := fun h => hk' (congrArg Fin.val h)
          simp [stepTwoAutomaton, z0, hk', hne]
      | ncZero k' =>
        by_cases hk : k.1 + 1 < s - 1
        · simp [stepTwoAutomaton, z0, hk, Fin.ext_iff]
        · have hne : k'.1 ≠ k.1 + 1 := by omega
          simp [stepTwoAutomaton, z0, hk, hne]
      | _ => simp [stepTwoAutomaton, z0]
    simp_rw [hmat, add_mul, Finset.sum_add_distrib]
    have hsum1 : ∑ x : StepTwoState s,
        (if x = .commZero ⟨k.1 + 1, by omega⟩ then
          ((MvPolynomial.X (Sum.inr ⟨k.1 + 1, by omega⟩) * MvPolynomial.X (Sum.inl z0) :
            StepTwoCoeff K s)) • (1 : StepTwoAlg K s)
        else 0) *
          (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) x q =
        if q = .commPos ⟨k.1 + 1, by omega⟩ then
          (MvPolynomial.X (Sum.inr ⟨k.1 + 1, by omega⟩) *
            liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pat.toWord :
              FreeAlgebra K (Fin s)))) • 1
        else 0 := by
      simp_rw [ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmid.1, mul_ite, mul_zero,
        hcombine_comm]
    have hsum2 : ∑ x : StepTwoState s,
        (if hk : k.1 + 1 < s - 1 then
          if x = .ncZero ⟨k.1 + 1, hk⟩ then FreeAlgebra.ι (StepTwoCoeff K s) z0 else 0
        else 0) *
          (stepTwoAutomaton K s hs).evalWord ((FreeMonoid.of z0) ^ (pat.exp z0 - 1) * tailW) x q =
        if hk : k.1 + 1 < s - 1 then
          if q = .ncPos ⟨k.1 + 1, hk⟩ then
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) pat.toWord
          else 0
        else 0 := by
      by_cases hk : k.1 + 1 < s - 1
      · simp only [hk, ↓reduceDIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hmid.2, mul_ite, mul_zero, hcombine_nc]
      · simp [hk]
    rw [hsum1, hsum2]
    by_cases h1 : q = .commPos ⟨k.1 + 1, by omega⟩
    · subst h1
      by_cases hk : k.1 + 1 < s - 1 <;> simp [hk]
    · simp [h1]

/-- Gap-counter monomial accumulated on a subset `J ⊆ Fin m` of cardinality `k` (`k < s`):
each `j ∉ J` contributes `χ_{#{u ∈ J | u < j}}`. -/
noncomputable def partialChiMonomial (K : Type*) [CommSemiring K] {s m : ℕ}
    (J : Finset (Fin m)) (hcard : #J < s) : StepTwoCoeff K s :=
  ∏ j ∈ Finset.univ with j ∉ J,
    MvPolynomial.X (Sum.inr ⟨#(J.filter fun u => u < j),
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ J)) hcard⟩)

/-- Explicit product formula for `partialChiMonomial`. -/
theorem partialChiMonomial_eq (K : Type*) [CommSemiring K] {s m : ℕ}
    (J : Finset (Fin m)) (hcard : #J < s) :
    partialChiMonomial K J hcard =
      ∏ j ∈ Finset.univ with j ∉ J,
        MvPolynomial.X (Sum.inr ⟨#(J.filter fun u => u < j),
          lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ J)) hcard⟩) := by
  rw [partialChiMonomial]

/-- For `#J = s - 1`, `partialChiMonomial` agrees with `chiMonomial` (`main.tex:790`). -/
theorem partialChiMonomial_eq_chiMonomial {K : Type*} [CommSemiring K] {s D₂ : ℕ}
    (hs : 2 ≤ s) (J : Finset (Fin D₂)) (hcard : #J = s - 1) :
    partialChiMonomial K J (by omega) = chiMonomial K J hcard := by
  classical
  let ord : Fin (s - 1) → Fin D₂ := fun r =>
    (J.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
  have hord_strict : StrictMono ord := by
    intro r₁ r₂ hlt
    have hle := List.pairwise_iff_getElem.mp (J.pairwise_sort (· ≤ ·)) r₁.1 r₂.1
      (by rw [Finset.length_sort, hcard]; exact r₁.2)
      (by rw [Finset.length_sort, hcard]; exact r₂.2) hlt
    have hne : ord r₁ ≠ ord r₂ := fun h =>
      Nat.ne_of_lt hlt ((List.Nodup.getElem_inj_iff (J.sort_nodup (· ≤ ·))).mp h)
    exact lt_of_le_of_ne hle hne
  have hord_mem : ∀ r : Fin (s - 1), ord r ∈ J := fun r =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  let bucket (j : Fin D₂) : Fin s :=
    ⟨#(J.filter fun u => u < j),
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ J)) (by omega)⟩
  rw [partialChiMonomial, chiMonomial]
  have hgroup := Finset.prod_fiberwise_of_maps_to (s := Finset.univ.filter fun j : Fin D₂ => j ∉ J)
    (t := (Finset.univ : Finset (Fin s))) (g := bucket) (fun _ _ => Finset.mem_univ _)
    (fun j => MvPolynomial.X (Sum.inr (bucket j)) : Fin D₂ → StepTwoCoeff K s)
  rw [← hgroup]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hconst : ∏ j ∈ (Finset.univ.filter fun j : Fin D₂ => j ∉ J) with bucket j = k,
      (MvPolynomial.X (Sum.inr (bucket j)) : StepTwoCoeff K s) =
      (MvPolynomial.X (Sum.inr k)) ^
        #((Finset.univ.filter fun j : Fin D₂ => j ∉ J).filter fun j => bucket j = k) := by
    rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  rw [hconst]
  congr 1
  have hcnt_ord : ∀ r : Fin (s - 1), #(J.filter fun u => u < ord r) = r.1 := by
    intro r
    have hbi : J.filter (fun u => u < ord r) =
        Finset.image ord (Finset.univ.filter fun i : Fin (s - 1) => i.1 < r.1) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huJ, hlt⟩
        have hu_s : u ∈ J.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr huJ
        rw [List.mem_iff_getElem] at hu_s
        obtain ⟨i, hi, rfl⟩ := hu_s
        have hi' : i < s - 1 := by rw [Finset.length_sort, hcard] at hi; exact hi
        refine ⟨⟨i, hi'⟩, ?_, rfl⟩
        by_contra hge
        have hri : r ≤ ⟨i, hi'⟩ := Fin.le_def.mpr (by dsimp at hge ⊢; omega)
        have hle := hord_strict.monotone hri
        exact not_lt_of_ge hle hlt
      · rintro ⟨i, hi, rfl⟩; exact ⟨hord_mem i, hord_strict hi⟩
    rw [hbi, Finset.card_image_of_injective _ hord_strict.injective]
    have hbi2 : (Finset.univ.filter fun i : Fin (s - 1) => i.1 < r.1) =
        Finset.image (fun t : Fin r.1 => (⟨t.1, Nat.lt_trans t.2 r.2⟩ : Fin (s - 1)))
          Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨i.1, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩
    have hinj_r : Function.Injective
        (fun t : Fin r.1 => (⟨t.1, Nat.lt_trans t.2 r.2⟩ : Fin (s - 1))) :=
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (s - 1) → ℕ) h)
    rw [hbi2, Finset.card_image_of_injective _ hinj_r, Finset.card_univ, Fintype.card_fin]
  have hinterval : ∀ (a b : ℕ), a ≤ b → b ≤ D₂ →
      #(Finset.univ.filter fun j : Fin D₂ => a ≤ j.1 ∧ j.1 < b) = b - a := by
    intro a b hab hb
    have hbi : (Finset.univ.filter fun j : Fin D₂ => a ≤ j.1 ∧ j.1 < b) =
        Finset.image (fun t : Fin (b - a) => (⟨a + t.1, by omega⟩ : Fin D₂)) Finset.univ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u.1 - a, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨t, ht⟩ => by subst ht; dsimp; omega⟩
    have hinj_ab : Function.Injective
        (fun t : Fin (b - a) => (⟨a + t.1, by omega⟩ : Fin D₂)) := fun _ _ h => by
      ext; have := congrArg Fin.val h; dsimp at this; omega
    rw [hbi, Finset.card_image_of_injective _ hinj_ab, Finset.card_univ, Fintype.card_fin]
  have hmono_b : ∀ a b : Fin D₂, a ≤ b → #(J.filter fun u => u < a) ≤ #(J.filter fun u => u < b) :=
    fun _ _ hle => Finset.card_le_card fun _ hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
  have hgt_card : ∀ (r : Fin (s - 1)) (j : Fin D₂), ord r < j →
      r.1 + 1 ≤ #(J.filter fun u => u < j) := by
    intro r j hlt
    have hsub : insert (ord r) (J.filter fun u => u < ord r) ⊆ J.filter (fun u => u < j) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_filter] at hu ⊢
      rcases hu with rfl | ⟨huJ, hult⟩
      · exact ⟨hord_mem r, hlt⟩
      · exact ⟨huJ, lt_trans hult hlt⟩
    have hcle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), hcnt_ord r] at hcle
    exact hcle
  have hpos_s1 : 0 < s - 1 := by omega
  simp only [chiExp]
  by_cases hk : k.1 < s - 1
  · simp only [hk, ↓reduceDIte]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte]
      have hset : ((Finset.univ.filter fun j : Fin D₂ => j ∉ J).filter fun j => bucket j = k) =
          Finset.univ.filter fun j : Fin D₂ => 0 ≤ j.1 ∧ j.1 < (ord ⟨0, by omega⟩).1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, bucket, Fin.ext_iff,
          hk0]
        constructor
        · rintro ⟨hjnot, hb0⟩
          by_contra hge
          have hlt : (ord ⟨0, by omega⟩) < j := by
            have hne : ord ⟨0, by omega⟩ ≠ j := fun h => hjnot (h ▸ hord_mem _)
            exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne
          have := hgt_card ⟨0, by omega⟩ j hlt; dsimp at this; omega
        · intro hlt
          refine ⟨fun hjJ => ?_, ?_⟩
          · have hj_s : j ∈ J.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hjJ
            rw [List.mem_iff_getElem] at hj_s
            obtain ⟨i, hi, rfl⟩ := hj_s
            have hi' : i < s - 1 := by rw [Finset.length_sort, hcard] at hi; exact hi
            have hle : (ord ⟨0, by omega⟩).1 ≤ (ord ⟨i, hi'⟩).1 :=
              hord_strict.monotone (Fin.le_def.mpr (Nat.zero_le i))
            dsimp only [ord] at hle hlt; omega
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u huJ hult
            have hu_s : u ∈ J.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr huJ
            rw [List.mem_iff_getElem] at hu_s
            obtain ⟨i, hi, rfl⟩ := hu_s
            have hi' : i < s - 1 := by rw [Finset.length_sort, hcard] at hi; exact hi
            have hle : (ord ⟨0, by omega⟩).1 ≤ (ord ⟨i, hi'⟩).1 :=
              hord_strict.monotone (Fin.le_def.mpr (Nat.zero_le i))
            have hult' : (ord ⟨i, hi'⟩).1 < j.1 := hult
            omega
      rw [hset, hinterval 0 (ord ⟨0, by omega⟩).1 (Nat.zero_le _) (le_of_lt (ord _).2),
        Nat.sub_zero]
    · simp only [hk0, ↓reduceDIte]
      have hset : ((Finset.univ.filter fun j : Fin D₂ => j ∉ J).filter fun j => bucket j = k) =
          Finset.univ.filter fun j : Fin D₂ =>
            (ord ⟨k.1 - 1, by omega⟩).1 + 1 ≤ j.1 ∧ j.1 < (ord ⟨k.1, hk⟩).1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bucket, Fin.ext_iff]
        constructor
        · rintro ⟨hjnot, hbk⟩
          constructor
          · by_contra hlt
            have hle := hmono_b j (ord ⟨k.1 - 1, by omega⟩) (Fin.le_def.mpr (by omega))
            rw [hbk, hcnt_ord ⟨k.1 - 1, by omega⟩] at hle; dsimp at hle; omega
          · by_contra hge
            have hlt : ord ⟨k.1, hk⟩ < j := by
              have hne : ord ⟨k.1, hk⟩ ≠ j := fun h => hjnot (h ▸ hord_mem _)
              exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne
            have := hgt_card ⟨k.1, hk⟩ j hlt; dsimp at this; omega
        · rintro ⟨hlo, hhi⟩
          have hge_b : k.1 ≤ #(J.filter fun u => u < j) := by
            have := hgt_card ⟨k.1 - 1, by omega⟩ j (Fin.lt_def.mpr (by omega))
            dsimp at this; omega
          have hle_b : #(J.filter fun u => u < j) ≤ k.1 := by
            have h := hmono_b j (ord ⟨k.1, hk⟩) (Fin.le_def.mpr (le_of_lt hhi))
            rw [hcnt_ord ⟨k.1, hk⟩] at h; exact h
          refine ⟨fun hjJ => ?_, by omega⟩
          have hj_s : j ∈ J.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hjJ
          rw [List.mem_iff_getElem] at hj_s
          obtain ⟨i, hi, rfl⟩ := hj_s
          have hi' : i < s - 1 := by rw [Finset.length_sort, hcard] at hi; exact hi
          have hbi := hcnt_ord ⟨i, hi'⟩
          have hi_eq : i = k.1 := by dsimp [ord] at hge_b hle_b hbi; omega
          have hji : (ord ⟨i, hi'⟩).1 = (ord ⟨k.1, hk⟩).1 :=
            congrArg Fin.val (congrArg ord (Fin.ext hi_eq))
          dsimp [ord] at hhi hji; omega
      rw [hset, hinterval ((ord ⟨k.1 - 1, by omega⟩).1 + 1) (ord ⟨k.1, hk⟩).1
        (by have := hord_strict (show (⟨k.1 - 1, by omega⟩ : Fin (s - 1)) < ⟨k.1, hk⟩ by
          exact Fin.lt_def.mpr (by dsimp; omega)); exact Nat.succ_le_of_lt this)
        (le_of_lt (ord _).2)]
      dsimp only [ord]; omega
  · simp only [hk, hpos_s1, ↓reduceDIte]
    have hk_eq : k.1 = s - 1 := by omega
    have hset : ((Finset.univ.filter fun j : Fin D₂ => j ∉ J).filter fun j => bucket j = k) =
        Finset.univ.filter fun j : Fin D₂ =>
          (ord ⟨s - 2, by omega⟩).1 + 1 ≤ j.1 ∧ j.1 < D₂ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.2, and_true, bucket, Fin.ext_iff,
        hk_eq]
      constructor
      · rintro ⟨_, hbk⟩
        by_contra hlt
        have hle := hmono_b j (ord ⟨s - 2, by omega⟩) (Fin.le_def.mpr (by omega))
        rw [hbk, hcnt_ord ⟨s - 2, by omega⟩] at hle; dsimp at hle; omega
      · intro hlo
        have hge_b : s - 1 ≤ #(J.filter fun u => u < j) := by
          have := hgt_card ⟨s - 2, by omega⟩ j (Fin.lt_def.mpr (by omega))
          dsimp at this; omega
        have hle_b : #(J.filter fun u => u < j) ≤ s - 1 :=
          (Finset.card_le_card (Finset.filter_subset _ J)).trans (le_of_eq hcard)
        refine ⟨fun hjJ => ?_, by omega⟩
        have hj_s : j ∈ J.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hjJ
        rw [List.mem_iff_getElem] at hj_s
        obtain ⟨i, hi, rfl⟩ := hj_s
        have hi' : i < s - 1 := by rw [Finset.length_sort, hcard] at hi; exact hi
        have hbi := hcnt_ord ⟨i, hi'⟩
        dsimp [ord] at hge_b hbi; omega
    rw [hset, hinterval ((ord ⟨s - 2, by omega⟩).1 + 1) D₂ (by omega) le_rfl]
    dsimp only [ord]; omega

end Papers.arxiv_2411_06569
