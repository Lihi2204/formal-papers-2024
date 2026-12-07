module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Pi
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2408_15648.CoprimePolynomialElim
public import Papers.arxiv_2408_15648.PolyPrimeWeight
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Box Sieve Tail Bound for Coprime Integer Polynomials

Formalizes Poonen's tail sieve estimate (`\cite[Lemma~5.1]{Poonensquarefree}`, invoked in Section
4.3 of `arXiv:2408.15648v3`) for integer multivariate polynomials `f, g ∈ ℤ[X_0, …, X_{m-1}]`
that are relatively prime in `ℚ[X_0, …, X_{m-1}]`: as `Z → ∞`, the upper box density along
`Filter.pi fun _ : Fin m ↦ Filter.atTop` of integer tuples `C ∈ ℤ^m` at which some prime `p > Z`
simultaneously divides `f(C)` and `g(C)` tends to `0` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.boxCard`, `Papers.arxiv_2408_15648.boxCard_def`: cardinality of the
  integer box `{C : Fin m → ℤ | ∀ i, |(C i : ℝ)| ≤ r i}` (re-exported from `PolyPrimeWeight`).
* `Papers.arxiv_2408_15648.coprimeTailCount`, `Papers.arxiv_2408_15648.coprimeTailCount_def`:
  number of integer tuples in the box `r` where some prime `p > Z` divides both `f(C)` and `g(C)`
  (re-exported from `PolyPrimeWeight`).
* `Papers.arxiv_2408_15648.tendsto_limsup_coprime_prime_div_box`: as `Z → ∞`, the `limsup` over
  expanding coordinate boxes `r → ∞` of `coprimeTailCount f g Z r / boxCard r` tends to `0`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 4.3 (`v5_Submitted.tex:920-923, 965-968`, citing Poonen,
  *Squarefree values of multivariable polynomials*, Lemma 5.1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial Topology

/-! ### 1. Coordinate permutations and filter helpers -/

private lemma coprimeBoxRatio_comp_perm {m : ℕ} (f g : MvPolynomial (Fin m) ℤ) (Z : ℝ)
    (r : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    coprimeBoxRatio (MvPolynomial.rename σ.symm f) (MvPolynomial.rename σ.symm g) Z (r ∘ σ) =
      coprimeBoxRatio f g Z r := by
  have hbox : boxCard (r ∘ σ) = boxCard r := by
    rw [boxCard_def, boxCard_def]
    refine Nat.card_congr
      { toFun := fun ⟨C', hC'⟩ ↦ ⟨C' ∘ σ.symm, fun j ↦ by simpa using hC' (σ.symm j)⟩
        invFun := fun ⟨C, hC⟩ ↦ ⟨C ∘ σ, fun i ↦ hC (σ i)⟩
        left_inv := fun ⟨C', _⟩ ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (funext fun j ↦ by simp) }
  have htail : coprimeTailCount (MvPolynomial.rename σ.symm f)
      (MvPolynomial.rename σ.symm g) Z (r ∘ σ) = coprimeTailCount f g Z r := by
    rw [coprimeTailCount_def, coprimeTailCount_def]
    refine Nat.card_congr
      { toFun := fun ⟨C', hC', hp⟩ ↦ ⟨C' ∘ σ.symm, fun j ↦ by simpa using hC' (σ.symm j), by
          simpa only [MvPolynomial.eval_rename] using hp⟩
        invFun := fun ⟨C, hC, hp⟩ ↦ ⟨C ∘ σ, fun i ↦ hC (σ i), by
          have hcomp : (C ∘ σ) ∘ σ.symm = C := funext fun j ↦ by simp
          simpa only [MvPolynomial.eval_rename, hcomp] using hp⟩
        left_inv := fun ⟨C', _, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun ⟨C, _, _⟩ ↦ Subtype.ext (funext fun j ↦ by simp) }
  rw [coprimeBoxRatio_def, coprimeBoxRatio_def, hbox, htail]

private lemma isRelPrime_rename_rat {m : ℕ} {f g : MvPolynomial (Fin m) ℤ}
    (hcop : IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (σ : Equiv.Perm (Fin m)) :
    IsRelPrime ((MvPolynomial.rename σ f).map (Int.castRingHom ℚ))
      ((MvPolynomial.rename σ g).map (Int.castRingHom ℚ)) := by
  let e := MvPolynomial.renameEquiv ℚ σ
  rw [MvPolynomial.map_rename, MvPolynomial.map_rename]
  intro d hdf hdg
  rcases hdf with ⟨q₁, hq₁⟩
  rcases hdg with ⟨q₂, hq₂⟩
  have hu : IsUnit (e.symm d) := by
    refine hcop ⟨e.symm q₁, ?_⟩ ⟨e.symm q₂, ?_⟩
    · rw [← map_mul]; exact e.injective (by simpa [e] using hq₁)
    · rw [← map_mul]; exact e.injective (by simpa [e] using hq₂)
  simpa using hu.map e.toRingEquiv.toRingHom

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_box_ge {m : ℕ} (R : ℝ) :
    ∀ᶠ r : Fin m → ℝ in (Filter.pi fun _ : Fin m ↦ Filter.atTop), ∀ i, R ≤ r i :=
  Filter.eventually_pi fun _ ↦ Filter.eventually_ge_atTop R

private lemma limsup_comp_le_of_tendsto_mem_Icc {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    [l₁.NeBot] {v : α → β} {u : β → ℝ} {a b : ℝ} (hv : Filter.Tendsto v l₁ l₂)
    (hu : ∀ᶠ y in l₂, u y ∈ Set.Icc a b) :
    Filter.limsup (u ∘ v) l₁ ≤ Filter.limsup u l₂ := by
  have hmap_ne : (Filter.map v l₁).NeBot := Filter.map_neBot
  have hu_map : ∀ᶠ y in Filter.map v l₁, u y ∈ Set.Icc a b := hv.eventually hu
  exact hv.limsup_comp_le_limsup (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hu_map)
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hu)

/-! ### 2. Elimination fiber inequality and proof of Poonen's tail sieve lemma -/

private lemma elimination_antitone_ratio_le {n : ℕ} {f g : MvPolynomial (Fin (n + 1)) ℤ}
    {A B : MvPolynomial (Fin (n + 1)) ℤ} {H : MvPolynomial (Fin n) ℤ}
    (hbez : A * f + B * g = MvPolynomial.rename Fin.succ H)
    {M_bad : ℕ} (hM_pos : 0 < M_bad)
    {pairs : List (MvPolynomial (Fin n) ℤ × MvPolynomial (Fin n) ℤ)}
    (hcover : ∀ {L : Type} [CommRing L] [IsDomain L] (φ : ℤ →+* L) (Q : Fin n → L),
      φ M_bad ≠ 0 →
      (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φ Q) = 0 →
      (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φ Q) = 0 →
      ∃ uw ∈ pairs, MvPolynomial.eval₂ φ Q uw.1 = 0 ∧ MvPolynomial.eval₂ φ Q uw.2 = 0)
    {Z : ℝ} (hZM : (M_bad : ℝ) ≤ Z) {r' : Fin (n + 1) → ℝ} (hr' : ∀ i, 0 ≤ r' i) :
    let D := max (MvPolynomial.finSuccEquiv ℤ n f).natDegree
      (MvPolynomial.finSuccEquiv ℤ n g).natDegree
    coprimeBoxRatio f g Z r' ≤
      (∑ uw : {x // x ∈ pairs}, coprimeBoxRatio uw.1.1 uw.1.2 Z (Fin.tail r')) +
        (∑ y ∈ intBoxFinset (Fin.tail r'), polyPrimeWeight H D Z (r' 0) y) /
          ((intBoxFinset (Fin.tail r')).card : ℝ) := by
  classical
  intro D
  have htail_nn : ∀ j : Fin n, 0 ≤ Fin.tail r' j := fun j ↦ hr' j.succ
  have hseg_pos : (0 : ℝ) < ((boxSeg (r' 0)).card : ℝ) := Nat.cast_pos.mpr (card_boxSeg_pos (r' 0))
  have htail_pos : (0 : ℝ) < ((intBoxFinset (Fin.tail r')).card : ℝ) :=
    Nat.cast_pos.mpr (card_intBox_pos (Fin.tail r'))
  let tailPred := fun {m : ℕ} (u w : MvPolynomial (Fin m) ℤ) (C : Fin m → ℤ) ↦
    ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
      (p : ℤ) ∣ MvPolynomial.eval C u ∧ (p : ℤ) ∣ MvPolynomial.eval C w
  have hfiber : ∀ y ∈ intBoxFinset (Fin.tail r'),
      (((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)).card : ℝ) /
        ((boxSeg (r' 0)).card : ℝ) ≤
      (∑ uw : {x // x ∈ pairs}, if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0) +
        polyPrimeWeight H D Z (r' 0) y := by
    intro y _
    by_cases hdeg_y : ∃ uw ∈ pairs, tailPred uw.1 uw.2 y
    · rcases hdeg_y with ⟨uw₀, huw₀_mem, htail_uw₀⟩
      have h1 : (((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)).card : ℝ) /
          ((boxSeg (r' 0)).card : ℝ) ≤ 1 :=
        (div_le_one hseg_pos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      have hsum_ge1 : (1 : ℝ) ≤
          ∑ uw : {x // x ∈ pairs}, if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0 := by
        let idx : {x // x ∈ pairs} := ⟨uw₀, huw₀_mem⟩
        calc (1 : ℝ) = if tailPred idx.1.1 idx.1.2 y then (1 : ℝ) else 0 := by
              simp [idx, htail_uw₀]
          _ ≤ ∑ uw : {x // x ∈ pairs}, if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun uw : {x // x ∈ pairs} ↦
                  if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ idx)
      have hwt_nn : 0 ≤ polyPrimeWeight H D Z (r' 0) y :=
        (polyPrimeWeight_mem_Icc H D Z (r' 0) y).1
      linarith
    · have hsum_zero :
          (∑ uw : {x // x ∈ pairs}, if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun uw _ ↦ ?_
        have hnot : ¬ tailPred uw.1.1 uw.1.2 y := fun h ↦ hdeg_y ⟨uw.1, uw.2, h⟩
        simp [hnot]
      rw [hsum_zero, zero_add]
      by_cases hHy : MvPolynomial.eval y H = 0
      · have hwt1 : polyPrimeWeight H D Z (r' 0) y = 1 := by simp [polyPrimeWeight_def, hHy]
        rw [hwt1]
        exact (div_le_one hseg_pos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      · have hwt_eq : polyPrimeWeight H D Z (r' 0) y =
            min 1 (∑ p ∈ (MvPolynomial.eval y H).natAbs.primeFactors.filter fun p : ℕ ↦ Z < (p : ℝ),
              (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg (r' 0)).card : ℝ))) := by
          simp [polyPrimeWeight_def, hHy]
        rw [hwt_eq]
        refine le_min ((div_le_one hseg_pos).mpr (by exact_mod_cast Finset.card_filter_le _ _)) ?_
        let PF_H := (MvPolynomial.eval y H).natAbs.primeFactors.filter fun p : ℕ ↦ Z < (p : ℝ)
        let U_p := fun p : ℕ ↦ (boxSeg (r' 0)).filter fun u ↦
          (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) f ∧
            (p : ℤ) ∣ MvPolynomial.eval (Fin.cons u y) g
        have hsub_union :
            ((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)) ⊆
              PF_H.biUnion U_p := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_seg, p, hp_pr, hp_Z, hdvd_f, hdvd_g⟩
          have hdvd_H : (p : ℤ) ∣ MvPolynomial.eval y H := by
            have hval := congr_arg (MvPolynomial.eval (Fin.cons u y)) hbez
            rw [map_add, map_mul, map_mul, MvPolynomial.eval_rename] at hval
            change _ = MvPolynomial.eval y H at hval
            rw [← hval]
            exact dvd_add (hdvd_f.mul_left _) (hdvd_g.mul_left _)
          refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, Int.natCast_dvd.mp hdvd_H,
              Int.natAbs_ne_zero.mpr hHy⟩, hp_Z⟩,
            Finset.mem_filter.mpr ⟨hu_seg, hdvd_f, hdvd_g⟩⟩
        have hUp_div : ∀ p ∈ PF_H,
            ((U_p p).card : ℝ) / ((boxSeg (r' 0)).card : ℝ) ≤
              (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg (r' 0)).card : ℝ)) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_Z⟩
          have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
          let _ : NeZero p := ⟨hp_pr.ne_zero⟩
          let _ : Fact p.Prime := ⟨hp_pr⟩
          let φp := Int.castRingHom (ZMod p)
          let y_mod : Fin n → ZMod p := fun j ↦ (y j : ZMod p)
          have hM_ne : φp M_bad ≠ 0 := by
            rw [map_natCast]
            intro h0
            have hdvd_M : p ≤ M_bad :=
              Nat.le_of_dvd hM_pos ((ZMod.natCast_eq_zero_iff M_bad p).mp h0)
            have hlt_M : M_bad < p := by
              exact_mod_cast lt_of_le_of_lt hZM hp_Z
            omega
          let F_mod := (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φp y_mod)
          let G_mod := (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φp y_mod)
          have hFG_not_both : F_mod ≠ 0 ∨ G_mod ≠ 0 := by
            by_contra hboth
            push Not at hboth
            obtain ⟨uw, huw_mem, hu0, hw0⟩ := hcover φp y_mod hM_ne hboth.1 hboth.2
            have hdvd_u : (p : ℤ) ∣ MvPolynomial.eval y uw.1 := by
              have heq_u : ((MvPolynomial.eval y uw.1 : ℤ) : ZMod p) =
                  MvPolynomial.eval₂ φp y_mod uw.1 :=
                MvPolynomial.hom_eval₂ uw.1 (RingHom.id ℤ) φp y
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (heq_u.trans hu0)
            have hdvd_w : (p : ℤ) ∣ MvPolynomial.eval y uw.2 := by
              have heq_w : ((MvPolynomial.eval y uw.2 : ℤ) : ZMod p) =
                  MvPolynomial.eval₂ φp y_mod uw.2 :=
                MvPolynomial.hom_eval₂ uw.2 (RingHom.id ℤ) φp y
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (heq_w.trans hw0)
            exact hdeg_y ⟨uw, huw_mem, p, hp_pr, hp_Z, hdvd_u, hdvd_w⟩
          rcases hFG_not_both with hF_ne | hG_ne
          · have hsub_F : U_p p ⊆ (boxSeg (r' 0)).filter
                fun u : ℤ ↦ Polynomial.eval (u : ZMod p) F_mod = 0 := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu_seg, hdvd_f, _⟩
              refine Finset.mem_filter.mpr ⟨hu_seg, ?_⟩
              have hz : ((MvPolynomial.eval (Fin.cons u y) f : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_f
              have hcons_mod : (fun i ↦ (((Fin.cons u y : Fin (n + 1) → ℤ) i : ℤ) : ZMod p)) =
                  Fin.cons (u : ZMod p) y_mod := by
                ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
              have heval : ((MvPolynomial.eval (Fin.cons u y) f : ℤ) : ZMod p) =
                  MvPolynomial.eval₂ φp (Fin.cons (u : ZMod p) y_mod) f := by
                rw [← hcons_mod]
                exact MvPolynomial.hom_eval₂ f (RingHom.id ℤ) φp (Fin.cons u y)
              rw [heval, eval₂_cons_eq_eval_map_finSuccEquiv] at hz
              exact hz
            exact (div_le_div_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card hsub_F) hseg_pos.le).trans
              (card_boxSeg_poly_eval_zero_div_le (r' 0) hF_ne
                (Polynomial.natDegree_map_le.trans (le_max_left _ _)))
          · have hsub_G : U_p p ⊆ (boxSeg (r' 0)).filter
                fun u : ℤ ↦ Polynomial.eval (u : ZMod p) G_mod = 0 := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu_seg, _, hdvd_g⟩
              refine Finset.mem_filter.mpr ⟨hu_seg, ?_⟩
              have hz : ((MvPolynomial.eval (Fin.cons u y) g : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_g
              have hcons_mod : (fun i ↦ (((Fin.cons u y : Fin (n + 1) → ℤ) i : ℤ) : ZMod p)) =
                  Fin.cons (u : ZMod p) y_mod := by
                ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
              have heval : ((MvPolynomial.eval (Fin.cons u y) g : ℤ) : ZMod p) =
                  MvPolynomial.eval₂ φp (Fin.cons (u : ZMod p) y_mod) g := by
                rw [← hcons_mod]
                exact MvPolynomial.hom_eval₂ g (RingHom.id ℤ) φp (Fin.cons u y)
              rw [heval, eval₂_cons_eq_eval_map_finSuccEquiv] at hz
              exact hz
            exact (div_le_div_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card hsub_G) hseg_pos.le).trans
              (card_boxSeg_poly_eval_zero_div_le (r' 0) hG_ne
                (Polynomial.natDegree_map_le.trans (le_max_right _ _)))
        have hcard_union :
            (((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)).card : ℝ) ≤
              ∑ p ∈ PF_H, ((U_p p).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
        calc (((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)).card : ℝ) /
                ((boxSeg (r' 0)).card : ℝ)
            ≤ (∑ p ∈ PF_H, ((U_p p).card : ℝ)) / ((boxSeg (r' 0)).card : ℝ) :=
              div_le_div_of_nonneg_right hcard_union hseg_pos.le
          _ = ∑ p ∈ PF_H, ((U_p p).card : ℝ) / ((boxSeg (r' 0)).card : ℝ) :=
              Finset.sum_div _ _ _
          _ ≤ ∑ p ∈ PF_H, (D : ℝ) * (1 / (p : ℝ) + 1 / ((boxSeg (r' 0)).card : ℝ)) :=
              Finset.sum_le_sum hUp_div
  have hratio_eq : coprimeBoxRatio f g Z r' =
      (∑ y ∈ intBoxFinset (Fin.tail r'),
        (((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)).card : ℝ) /
          ((boxSeg (r' 0)).card : ℝ)) / ((intBoxFinset (Fin.tail r')).card : ℝ) := by
    rw [coprimeBoxRatio_def, boxCard_eq_card_intBox hr', coprimeTailCount_eq_card_filter f g Z hr']
    have hcard_ind : (((intBoxFinset r').filter fun C ↦ tailPred f g C).card : ℝ) =
        ∑ C ∈ intBoxFinset r', if tailPred f g C then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_ind, sum_intBox_succ, card_intBox_succ]
    push_cast
    rw [← Finset.sum_div, div_div, mul_comm ((boxSeg (r' 0)).card : ℝ)]
    congr 2
    ext y
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have huw_sum_eq :
      (∑ y ∈ intBoxFinset (Fin.tail r'),
        ∑ uw : {x // x ∈ pairs}, if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0) /
        ((intBoxFinset (Fin.tail r')).card : ℝ) =
      ∑ uw : {x // x ∈ pairs}, coprimeBoxRatio uw.1.1 uw.1.2 Z (Fin.tail r') := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun uw _ ↦ ?_
    rw [coprimeBoxRatio_def, boxCard_eq_card_intBox htail_nn,
      coprimeTailCount_eq_card_filter uw.1.1 uw.1.2 Z htail_nn, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hratio_eq]
  calc (∑ y ∈ intBoxFinset (Fin.tail r'),
          (((boxSeg (r' 0)).filter fun u ↦ tailPred f g (Fin.cons u y)).card : ℝ) /
            ((boxSeg (r' 0)).card : ℝ)) / ((intBoxFinset (Fin.tail r')).card : ℝ)
      ≤ (∑ y ∈ intBoxFinset (Fin.tail r'),
          ((∑ uw : {x // x ∈ pairs}, if tailPred uw.1.1 uw.1.2 y then (1 : ℝ) else 0) +
            polyPrimeWeight H D Z (r' 0) y)) / ((intBoxFinset (Fin.tail r')).card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hfiber) htail_pos.le
    _ = (∑ uw : {x // x ∈ pairs}, coprimeBoxRatio uw.1.1 uw.1.2 Z (Fin.tail r')) +
          (∑ y ∈ intBoxFinset (Fin.tail r'), polyPrimeWeight H D Z (r' 0) y) /
            ((intBoxFinset (Fin.tail r')).card : ℝ) := by
        rw [Finset.sum_add_distrib, add_div, huw_sum_eq]

/-- Poonen's tail box-sieve estimate (`\cite[Lemma~5.1]{Poonensquarefree}`,
`v5_Submitted.tex:920-923, 965-968`): for `m ≥ 1` and integer polynomials
`f, g ∈ ℤ[X_0, …, X_{m-1}]` that are relatively prime in `ℚ[X_0, …, X_{m-1}]`, as `Z → ∞` the
upper box density along `Filter.pi fun _ : Fin m ↦ Filter.atTop` of integer tuples `C` at which
some prime `p > Z` divides both `f(C)` and `g(C)` tends to `0`. -/
theorem tendsto_limsup_coprime_prime_div_box {m : ℕ} (hm : 1 ≤ m) {f g : MvPolynomial (Fin m) ℤ}
    (hcop : IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    Filter.Tendsto
      (fun Z : ℝ ↦
        Filter.limsup
          (fun r : Fin m → ℝ ↦ (coprimeTailCount f g Z r : ℝ) / (boxCard r : ℝ))
          (Filter.pi fun _ : Fin m ↦ Filter.atTop))
      Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  revert f g hcop
  induction k with
  | zero =>
    intro f g hcop
    change Filter.Tendsto
      (fun Z : ℝ ↦ Filter.limsup (coprimeBoxRatio f g Z)
        (Filter.pi fun _ : Fin 1 ↦ Filter.atTop))
      Filter.atTop (𝓝 0)
    have hex_N : ∃ N : ℕ, 0 < N ∧ ∀ {Z : ℝ}, (N : ℝ) ≤ Z → ∀ r : Fin 1 → ℝ,
        (∀ i, 0 ≤ r i) → coprimeBoxRatio f g Z r = 0 := by
      rcases elim_var_zero_of_isRelPrime.{0} hcop with
        ⟨f₀, g₀, hf, hg, hcop₀⟩ | ⟨_, ⟨A, B, H, hH0, hbez⟩, _⟩
      · have hne : f₀ ≠ 0 ∨ g₀ ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rcases hboth with ⟨rfl, rfl⟩
          rw [map_zero] at hcop₀
          exact not_isUnit_zero (hcop₀ (dvd_zero 0) (dvd_zero 0))
        rcases hne with hf0 | hg0
        · have hc0 : f₀.coeff 0 ≠ 0 := fun h0 ↦ hf0 (by rw [f₀.eq_C_of_isEmpty, h0, map_zero])
          refine ⟨(f₀.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, fun {Z} hZN r hr ↦ ?_⟩
          rw [coprimeBoxRatio_def, coprimeTailCount_eq_card_filter f g Z hr]
          have hempty : ((intBoxFinset r).filter fun C ↦
              ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
                (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro C _ ⟨p, _, hpZ, hpf, _⟩
            rw [hf, f₀.eq_C_of_isEmpty, MvPolynomial.rename_C, MvPolynomial.eval_C] at hpf
            have hp_le : p ≤ (f₀.coeff 0).natAbs :=
              Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpf)
            have hp_lt : (f₀.coeff 0).natAbs < p := by
              exact_mod_cast lt_of_le_of_lt hZN hpZ
            omega
          simp [hempty]
        · have hc0 : g₀.coeff 0 ≠ 0 := fun h0 ↦ hg0 (by rw [g₀.eq_C_of_isEmpty, h0, map_zero])
          refine ⟨(g₀.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, fun {Z} hZN r hr ↦ ?_⟩
          rw [coprimeBoxRatio_def, coprimeTailCount_eq_card_filter f g Z hr]
          have hempty : ((intBoxFinset r).filter fun C ↦
              ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
                (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro C _ ⟨p, _, hpZ, _, hpg⟩
            rw [hg, g₀.eq_C_of_isEmpty, MvPolynomial.rename_C, MvPolynomial.eval_C] at hpg
            have hp_le : p ≤ (g₀.coeff 0).natAbs :=
              Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpg)
            have hp_lt : (g₀.coeff 0).natAbs < p := by
              exact_mod_cast lt_of_le_of_lt hZN hpZ
            omega
          simp [hempty]
      · have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦ hH0 (by rw [H.eq_C_of_isEmpty, h0, map_zero])
        refine ⟨(H.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, fun {Z} hZN r hr ↦ ?_⟩
        rw [coprimeBoxRatio_def, coprimeTailCount_eq_card_filter f g Z hr]
        have hempty : ((intBoxFinset r).filter fun C ↦
            ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
              (p : ℤ) ∣ MvPolynomial.eval C f ∧ (p : ℤ) ∣ MvPolynomial.eval C g) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro C _ ⟨p, _, hpZ, hpf, hpg⟩
          have hval := congr_arg (MvPolynomial.eval C) hbez
          rw [map_add, map_mul, map_mul, H.eq_C_of_isEmpty, MvPolynomial.rename_C,
            MvPolynomial.eval_C] at hval
          have hdvd_c : (p : ℤ) ∣ H.coeff 0 := by
            rw [← hval]
            exact dvd_add (hpf.mul_left _) (hpg.mul_left _)
          have hp_le : p ≤ (H.coeff 0).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hdvd_c)
          have hp_lt : (H.coeff 0).natAbs < p := by
            exact_mod_cast lt_of_le_of_lt hZN hpZ
          omega
        simp [hempty]
    obtain ⟨N, _, hzero⟩ := hex_N
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (N : ℝ)] with Z hZN
    symm
    have hev0 : coprimeBoxRatio f g Z =ᶠ[Filter.pi fun _ : Fin 1 ↦ Filter.atTop] fun _ ↦ (0 : ℝ) :=
      (eventually_box_ge 0).mono fun r hr ↦ hzero hZN r hr
    rw [Filter.limsup_congr hev0, Filter.limsup_const]
  | succ k ih =>
    intro f g hcop
    let n := 1 + k
    let l_m : Filter (Fin (n + 1) → ℝ) := Filter.pi fun _ : Fin (n + 1) ↦ Filter.atTop
    let l_n : Filter (Fin n → ℝ) := Filter.pi fun _ : Fin n ↦ Filter.atTop
    change Filter.Tendsto (fun Z : ℝ ↦ Filter.limsup (coprimeBoxRatio f g Z) l_m)
      Filter.atTop (𝓝 0)
    let term := fun (σ : Equiv.Perm (Fin (n + 1))) (Z : ℝ) (r : Fin (n + 1) → ℝ) ↦
      if Antitone (r ∘ σ) then
        coprimeBoxRatio (MvPolynomial.rename σ.symm f) (MvPolynomial.rename σ.symm g) Z (r ∘ σ)
      else 0
    have hterm_Icc : ∀ (σ : Equiv.Perm (Fin (n + 1))) (Z : ℝ),
        ∀ᶠ r in l_m, term σ Z r ∈ Set.Icc (0 : ℝ) 1 := by
      intro σ Z
      filter_upwards [eventually_box_ge (m := n + 1) 0] with r hr
      dsimp only [term]
      split_ifs
      · exact coprimeBoxRatio_mem_Icc _ _ Z (fun i ↦ hr (σ i))
      · exact ⟨le_rfl, zero_le_one⟩
    have hratio_Icc : ∀ Z : ℝ, ∀ᶠ r in l_m, coprimeBoxRatio f g Z r ∈ Set.Icc (0 : ℝ) 1 :=
      fun Z ↦ (eventually_box_ge (m := n + 1) 0).mono fun r hr ↦ coprimeBoxRatio_mem_Icc f g Z hr
    have hterm_tendsto : ∀ σ : Equiv.Perm (Fin (n + 1)),
        Filter.Tendsto (fun Z : ℝ ↦ Filter.limsup (term σ Z) l_m) Filter.atTop (𝓝 0) := by
      intro σ
      let f' := MvPolynomial.rename σ.symm f
      let g' := MvPolynomial.rename σ.symm g
      have hcop' : IsRelPrime (f'.map (Int.castRingHom ℚ)) (g'.map (Int.castRingHom ℚ)) :=
        isRelPrime_rename_rat hcop σ.symm
      let π_σ : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun r ↦ Fin.tail (r ∘ σ)
      have hπ_tendsto : Filter.Tendsto π_σ l_m l_n :=
        Filter.tendsto_pi.mpr fun j ↦ Filter.tendsto_eval_pi _ (σ j.succ)
      rcases elim_var_zero_of_isRelPrime.{0} hcop' with
        ⟨f₀, g₀, hf₀, hg₀, hcop₀⟩ |
        ⟨_, ⟨A, B, H, hH0, hbez⟩, ⟨M_bad, pairs, hM_pos, hpairs, hcover⟩⟩
      · have hle_tail : ∀ Z : ℝ,
            Filter.limsup (term σ Z) l_m ≤ Filter.limsup (coprimeBoxRatio f₀ g₀ Z) l_n := by
          intro Z
          have hdom : term σ Z ≤ᶠ[l_m] (coprimeBoxRatio f₀ g₀ Z ∘ π_σ) := by
            filter_upwards [eventually_box_ge (m := n + 1) 0] with r hr
            dsimp only [term, Function.comp_apply, π_σ]
            have hr_n : ∀ j : Fin n, 0 ≤ Fin.tail (r ∘ σ) j := fun j ↦ hr (σ j.succ)
            split_ifs
            · change coprimeBoxRatio f' g' Z (r ∘ σ) ≤
                coprimeBoxRatio f₀ g₀ Z (Fin.tail (r ∘ σ))
              have hr' : ∀ i : Fin (n + 1), 0 ≤ (r ∘ σ) i := fun i ↦ hr (σ i)
              rw [coprimeBoxRatio_def, coprimeBoxRatio_def, boxCard_eq_card_intBox hr',
                boxCard_eq_card_intBox hr_n, coprimeTailCount_eq_card_filter f' g' Z hr',
                coprimeTailCount_eq_card_filter f₀ g₀ Z hr_n, card_intBox_succ]
              have hprod_card :
                  ((intBoxFinset (r ∘ σ)).filter fun C ↦
                    ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
                      (p : ℤ) ∣ MvPolynomial.eval C f' ∧ (p : ℤ) ∣ MvPolynomial.eval C g').card =
                  (boxSeg ((r ∘ σ) 0)).card *
                    ((intBoxFinset (Fin.tail (r ∘ σ))).filter fun Q ↦
                      ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
                        (p : ℤ) ∣ MvPolynomial.eval Q f₀ ∧
                          (p : ℤ) ∣ MvPolynomial.eval Q g₀).card := by
                have hcard_prod := Finset.card_product (boxSeg ((r ∘ σ) 0))
                  ((intBoxFinset (Fin.tail (r ∘ σ))).filter fun Q ↦
                    ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧
                      (p : ℤ) ∣ MvPolynomial.eval Q f₀ ∧ (p : ℤ) ∣ MvPolynomial.eval Q g₀)
                rw [← hcard_prod]
                refine Finset.card_bij (fun C _ ↦ (C 0, Fin.tail C)) ?_ ?_ ?_
                · intro C hC
                  rcases Finset.mem_filter.mp hC with ⟨hC_box, p, hp_pr, hpZ, hpf, hpg⟩
                  rw [intBoxFinset_def, Fintype.mem_piFinset] at hC_box
                  rw [hf₀, MvPolynomial.eval_rename] at hpf
                  rw [hg₀, MvPolynomial.eval_rename] at hpg
                  refine Finset.mem_product.mpr ⟨hC_box 0, Finset.mem_filter.mpr ⟨?_,
                    p, hp_pr, hpZ, hpf, hpg⟩⟩
                  rw [intBoxFinset_def, Fintype.mem_piFinset]
                  exact fun j ↦ hC_box j.succ
                · intro C₁ _ C₂ _ heq
                  rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨h0, htail⟩
                  rw [← Fin.cons_self_tail C₁, ← Fin.cons_self_tail C₂, h0, htail]
                · rintro ⟨u, Q⟩ huQ
                  rcases Finset.mem_product.mp huQ with ⟨hu_seg, hQ_filt⟩
                  rcases Finset.mem_filter.mp hQ_filt with ⟨hQ_box, p, hp_pr, hpZ, hpf, hpg⟩
                  rw [intBoxFinset_def, Fintype.mem_piFinset] at hQ_box
                  refine ⟨Fin.cons u Q, Finset.mem_filter.mpr ⟨?_, p, hp_pr, hpZ, ?_, ?_⟩,
                    by simp⟩
                  · rw [intBoxFinset_def, Fintype.mem_piFinset]
                    exact Fin.cases hu_seg hQ_box
                  · rw [hf₀, MvPolynomial.eval_rename]; exact hpf
                  · rw [hg₀, MvPolynomial.eval_rename]; exact hpg
              rw [hprod_card]
              push_cast
              have hseg_ne : ((boxSeg ((r ∘ σ) 0)).card : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (card_boxSeg_pos _).ne'
              rw [mul_div_mul_left _ _ hseg_ne]
            · exact (coprimeBoxRatio_mem_Icc f₀ g₀ Z hr_n).1
          have hcomp_Icc : ∀ᶠ r in l_m,
              (coprimeBoxRatio f₀ g₀ Z ∘ π_σ) r ∈ Set.Icc (0 : ℝ) 1 :=
            hπ_tendsto.eventually ((eventually_box_ge (m := n) 0).mono
              fun y hy ↦ coprimeBoxRatio_mem_Icc f₀ g₀ Z hy)
          exact (Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc
            (hterm_Icc σ Z) hcomp_Icc hdom).trans
            (limsup_comp_le_of_tendsto_mem_Icc hπ_tendsto
              ((eventually_box_ge (m := n) 0).mono fun y hy ↦ coprimeBoxRatio_mem_Icc f₀ g₀ Z hy))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ih hcop₀)
          (fun Z ↦ (Filter.le_liminf_of_eventually_mem_Icc (hterm_Icc σ Z)).trans
            (Filter.liminf_le_limsup_of_eventually_mem_Icc (hterm_Icc σ Z)))
          hle_tail
      · let D := max (MvPolynomial.finSuccEquiv ℤ n f').natDegree
          (MvPolynomial.finSuccEquiv ℤ n g').natDegree
        obtain ⟨C₁, C₂, R_min, hC₁_nn, hC₂_nn, hRmin_ge1, havg_H⟩ := avg_polyPrimeWeight_le hH0 D
        have hdiv_tendsto : Filter.Tendsto
            (fun r : Fin (n + 1) → ℝ ↦ C₂ / r (σ (Fin.last n))) l_m (𝓝 0) := by
          have hev_top : Filter.Tendsto (fun r : Fin (n + 1) → ℝ ↦ r (σ (Fin.last n)))
              l_m Filter.atTop := Filter.tendsto_eval_pi _ (σ (Fin.last n))
          simpa [div_eq_mul_inv] using
            tendsto_const_nhds.mul hev_top.inv_tendsto_atTop
        have hupper_tendsto : Filter.Tendsto
            (fun Z : ℝ ↦
              (∑ uw : {x // x ∈ pairs},
                Filter.limsup (coprimeBoxRatio uw.1.1 uw.1.2 Z) l_n) +
              C₁ * tailPrimeSqSum Z)
            Filter.atTop (𝓝 0) := by
          have hsum_uw : Filter.Tendsto
              (fun Z : ℝ ↦ ∑ uw : {x // x ∈ pairs},
                Filter.limsup (coprimeBoxRatio uw.1.1 uw.1.2 Z) l_n)
              Filter.atTop (𝓝 0) :=
            tendsto_finset_sum_zero Finset.univ fun uw _ ↦ ih (hpairs uw.1 uw.2)
          have htail_Z : Filter.Tendsto (fun Z : ℝ ↦ C₁ * tailPrimeSqSum Z)
              Filter.atTop (𝓝 0) := by
            simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_tailPrimeSqSum
          simpa only [add_zero] using hsum_uw.add htail_Z
        have hlimsup_bd : ∀ᶠ Z : ℝ in Filter.atTop,
            Filter.limsup (term σ Z) l_m ≤
              (∑ uw : {x // x ∈ pairs},
                Filter.limsup (coprimeBoxRatio uw.1.1 uw.1.2 Z) l_n) +
              C₁ * tailPrimeSqSum Z := by
          filter_upwards [Filter.eventually_ge_atTop (max 1 (M_bad : ℝ))] with Z hZ
          have hZ1 : 1 ≤ Z := le_trans (le_max_left _ _) hZ
          have hZM : (M_bad : ℝ) ≤ Z := le_trans (le_max_right _ _) hZ
          let g_uw : {x // x ∈ pairs} → (Fin (n + 1) → ℝ) → ℝ :=
            fun uw r ↦ coprimeBoxRatio uw.1.1 uw.1.2 Z (π_σ r)
          let g_rem : (Fin (n + 1) → ℝ) → ℝ :=
            fun r ↦ C₁ * tailPrimeSqSum Z + C₂ / r (σ (Fin.last n))
          have hdom : term σ Z ≤ᶠ[l_m]
              fun r ↦ (∑ uw : {x // x ∈ pairs}, g_uw uw r) + g_rem r := by
            filter_upwards [eventually_box_ge (m := n + 1) R_min] with r hr
            have hr_nn : ∀ i, 0 ≤ r i :=
              fun i ↦ le_trans (le_trans zero_le_one hRmin_ge1) (hr i)
            have hr_last_pos : 0 < r (σ (Fin.last n)) :=
              lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hRmin_ge1) (hr (σ (Fin.last n)))
            dsimp only [term]
            split_ifs with hanti
            · have helim := elimination_antitone_ratio_le hbez hM_pos hcover hZM
                (fun i ↦ hr_nn (σ i))
              have htail_anti : Antitone (Fin.tail (r ∘ σ)) :=
                fun j₁ j₂ hj ↦ hanti (Fin.succ_le_succ_iff.mpr hj)
              have htail_mem : ∀ j : Fin n,
                  Fin.tail (r ∘ σ) j ∈ Set.Icc (r (σ (Fin.last n))) (r (σ 0)) :=
                fun j ↦ ⟨hanti (Fin.le_last j.succ), hanti (Fin.zero_le j.succ)⟩
              have havg := havg_H hZ1 (hr (σ (Fin.last n))) (hanti (Fin.zero_le (Fin.last n)))
                htail_anti htail_mem
              exact helim.trans (add_le_add le_rfl havg)
            · refine add_nonneg (Finset.sum_nonneg fun uw _ ↦ ?_) ?_
              · exact (coprimeBoxRatio_mem_Icc uw.1.1 uw.1.2 Z (fun j ↦ hr_nn (σ j.succ))).1
              · have hts_nn := tailPrimeSqSum_nonneg Z
                dsimp only [g_rem]
                positivity
          have hguw_Icc : ∀ uw : {x // x ∈ pairs}, ∀ᶠ r in l_m, g_uw uw r ∈ Set.Icc (0 : ℝ) 1 :=
            fun uw ↦ (eventually_box_ge (m := n + 1) 0).mono fun r hr ↦
              coprimeBoxRatio_mem_Icc uw.1.1 uw.1.2 Z (fun j ↦ hr (σ j.succ))
          have hsum_Icc : ∀ᶠ r in l_m,
              (∑ uw : {x // x ∈ pairs}, g_uw uw r) ∈
                Set.Icc (0 : ℝ) (Fintype.card {x // x ∈ pairs} : ℝ) := by
            filter_upwards [eventually_box_ge (m := n + 1) 0] with r hr
            refine ⟨Finset.sum_nonneg fun uw _ ↦
              (coprimeBoxRatio_mem_Icc uw.1.1 uw.1.2 Z (fun j ↦ hr (σ j.succ))).1, ?_⟩
            calc ∑ uw : {x // x ∈ pairs}, g_uw uw r
                ≤ ∑ _uw : {x // x ∈ pairs}, (1 : ℝ) :=
                  Finset.sum_le_sum fun uw _ ↦
                    (coprimeBoxRatio_mem_Icc uw.1.1 uw.1.2 Z (fun j ↦ hr (σ j.succ))).2
              _ = (Fintype.card {x // x ∈ pairs} : ℝ) := by simp
          have hgrem_tendsto : Filter.Tendsto g_rem l_m (𝓝 (C₁ * tailPrimeSqSum Z)) := by
            simpa only [add_zero] using tendsto_const_nhds.add hdiv_tendsto
          have hgrem_Icc : ∀ᶠ r in l_m,
              g_rem r ∈ Set.Icc (0 : ℝ) (C₁ * tailPrimeSqSum Z + C₂) := by
            filter_upwards [eventually_box_ge (m := n + 1) 1] with r hr1
            have hts_nn := tailPrimeSqSum_nonneg Z
            have hr_pos : 0 < r (σ (Fin.last n)) := lt_of_lt_of_le zero_lt_one (hr1 _)
            refine ⟨by dsimp only [g_rem]; positivity,
              add_le_add le_rfl (div_le_self hC₂_nn (hr1 _))⟩
          have hrhs_Icc : ∀ᶠ r in l_m,
              ((∑ uw : {x // x ∈ pairs}, g_uw uw r) + g_rem r) ∈
                Set.Icc (0 : ℝ)
                  ((Fintype.card {x // x ∈ pairs} : ℝ) + (C₁ * tailPrimeSqSum Z + C₂)) := by
            filter_upwards [hsum_Icc, hgrem_Icc] with r hs hg
            exact ⟨add_nonneg hs.1 hg.1, add_le_add hs.2 hg.2⟩
          calc Filter.limsup (term σ Z) l_m
              ≤ Filter.limsup (fun r ↦ (∑ uw : {x // x ∈ pairs}, g_uw uw r) + g_rem r) l_m :=
                Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc (hterm_Icc σ Z) hrhs_Icc hdom
            _ ≤ Filter.limsup (fun r ↦ ∑ uw : {x // x ∈ pairs}, g_uw uw r) l_m +
                  Filter.limsup g_rem l_m :=
                Filter.limsup_add_le_of_eventually_mem_Icc hsum_Icc hgrem_Icc
            _ ≤ (∑ uw : {x // x ∈ pairs}, Filter.limsup (g_uw uw) l_m) +
                  C₁ * tailPrimeSqSum Z := by
                rw [hgrem_tendsto.limsup_eq]
                exact add_le_add
                  (Filter.limsup_sum_le_sum_limsup_of_eventually_mem_Icc Finset.univ
                    fun uw _ ↦ hguw_Icc uw) le_rfl
            _ ≤ (∑ uw : {x // x ∈ pairs},
                  Filter.limsup (coprimeBoxRatio uw.1.1 uw.1.2 Z) l_n) +
                C₁ * tailPrimeSqSum Z := by
                refine add_le_add (Finset.sum_le_sum fun uw _ ↦ ?_) le_rfl
                exact limsup_comp_le_of_tendsto_mem_Icc hπ_tendsto
                  ((eventually_box_ge (m := n) 0).mono fun y hy ↦
                    coprimeBoxRatio_mem_Icc uw.1.1 uw.1.2 Z hy)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
          (Filter.Eventually.of_forall fun Z ↦
            (Filter.le_liminf_of_eventually_mem_Icc (hterm_Icc σ Z)).trans
              (Filter.liminf_le_limsup_of_eventually_mem_Icc (hterm_Icc σ Z)))
          hlimsup_bd
    have hsum_perm_tendsto : Filter.Tendsto
        (fun Z : ℝ ↦ ∑ σ : Equiv.Perm (Fin (n + 1)), Filter.limsup (term σ Z) l_m)
        Filter.atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun σ _ ↦ hterm_tendsto σ
    have hcover_perm : ∀ Z : ℝ,
        Filter.limsup (coprimeBoxRatio f g Z) l_m ≤
          ∑ σ : Equiv.Perm (Fin (n + 1)), Filter.limsup (term σ Z) l_m := by
      intro Z
      have hdom_perm : coprimeBoxRatio f g Z ≤ᶠ[l_m]
          fun r ↦ ∑ σ : Equiv.Perm (Fin (n + 1)), term σ Z r := by
        filter_upwards [eventually_box_ge (m := n + 1) 0] with r hr
        let σ₀ := Tuple.sortDesc r
        have hanti₀ : Antitone (r ∘ σ₀) := Tuple.antitone_sortDesc r
        calc coprimeBoxRatio f g Z r
            = coprimeBoxRatio (MvPolynomial.rename σ₀.symm f)
                (MvPolynomial.rename σ₀.symm g) Z (r ∘ σ₀) :=
              (coprimeBoxRatio_comp_perm f g Z r σ₀).symm
          _ = term σ₀ Z r := by simp [term, hanti₀]
          _ ≤ ∑ σ : Equiv.Perm (Fin (n + 1)), term σ Z r := by
              refine Finset.single_le_sum
                (f := fun σ : Equiv.Perm (Fin (n + 1)) ↦ term σ Z r)
                (fun σ _ ↦ ?_) (Finset.mem_univ σ₀)
              dsimp only [term]
              split_ifs
              · exact (coprimeBoxRatio_mem_Icc _ _ Z (fun i ↦ hr (σ i))).1
              · exact le_rfl
      have hsum_perm_Icc : ∀ᶠ r in l_m,
          (∑ σ : Equiv.Perm (Fin (n + 1)), term σ Z r) ∈
            Set.Icc (0 : ℝ) (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) := by
        filter_upwards [eventually_box_ge (m := n + 1) 0] with r hr
        refine ⟨Finset.sum_nonneg fun σ _ ↦ ?_, ?_⟩
        · dsimp only [term]
          split_ifs
          · exact (coprimeBoxRatio_mem_Icc _ _ Z (fun i ↦ hr (σ i))).1
          · exact le_rfl
        · calc ∑ σ : Equiv.Perm (Fin (n + 1)), term σ Z r
              ≤ ∑ _σ : Equiv.Perm (Fin (n + 1)), (1 : ℝ) := by
                refine Finset.sum_le_sum fun σ _ ↦ ?_
                dsimp only [term]
                split_ifs
                · exact (coprimeBoxRatio_mem_Icc _ _ Z (fun i ↦ hr (σ i))).2
                · exact zero_le_one
            _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) := by simp
      exact (Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc
        (hratio_Icc Z) hsum_perm_Icc hdom_perm).trans
        (Filter.limsup_sum_le_sum_limsup_of_eventually_mem_Icc Finset.univ
          fun σ _ ↦ hterm_Icc σ Z)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_perm_tendsto
      (fun Z ↦ (Filter.le_liminf_of_eventually_mem_Icc (hratio_Icc Z)).trans
        (Filter.liminf_le_limsup_of_eventually_mem_Icc (hratio_Icc Z)))
      hcover_perm

end Papers.arxiv_2408_15648
