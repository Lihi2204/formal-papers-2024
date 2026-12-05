module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Entropic Ruzsa Calculus and Basic Distance Inequalities

Definitions and core properties of entropic Ruzsa distance $\mathrm{d}[X; Y]$ (`\eqref{ruzsa-def}`),
partially conditional Ruzsa distance $\mathrm{d}[X; Y \mid W]$ (`\eqref{cond-form}`), uniform
distributions on finite subgroups, and Proposition `\label{ruzsa-calculus}` (`\ref{rc-i}`,
`\ref{rc-ii}`, `\ref{rc-v}`, `\ref{rc-vii}`, `\ref{rc-viii}`, `\ref{rc-ix}`, `\ref{rc-x}`).

## Main declarations
- `Papers.arxiv_2404_02244.ruzsaDistPMF`,
  `Papers.arxiv_2404_02244.ruzsaDistRV`: entropic Ruzsa distance `\eqref{ruzsa-def}`.
- `Papers.arxiv_2404_02244.condRuzsaDistRV`: partially conditional Ruzsa distance
  `\eqref{cond-form}`.
- `Papers.arxiv_2404_02244.uniformSubgroupPMF`: uniform distribution $U_H$ on a finite subgroup
  $H \le G$.
- `Papers.arxiv_2404_02244.ruzsaDistPMF_triangle`,
  `Papers.arxiv_2404_02244.ruzsaDistRV_triangle`: entropic Ruzsa triangle inequality
  (`\label{ruzsa-calculus}` `\ref{rc-i}`).
- `Papers.arxiv_2404_02244.max_entropyRV_sub_mutualInfoRV_le_entropyRV_add`:
  subadditivity lower bound (`\label{ruzsa-calculus}` `\ref{rc-ii}`).
- `Papers.arxiv_2404_02244.entropyRV_sub_le_of_indep_right`: conditional Ruzsa submodularity
  (`\label{ruzsa-calculus}` `\ref{rc-v}`).
- `Papers.arxiv_2404_02244.ruzsaDistRV_neg_right_le_three_mul`: Ruzsa negation bound
  $\mathrm{d}[X; -Y] \le 3 \mathrm{d}[X; Y]$ (`\label{ruzsa-calculus}` `\ref{rc-vii}`).
- `Papers.arxiv_2404_02244.condRuzsaDistRV_le_add_half_mutualInfoRV`,
  `Papers.arxiv_2404_02244.condRuzsaDistRV_add_right_le`: conditioning bounds
  (`\label{ruzsa-calculus}` `\ref{rc-viii}`, `\ref{rc-ix}`).
- `Papers.arxiv_2404_02244.entropyRV_add_sum_sub_le`,
  `Papers.arxiv_2404_02244.ruzsaDistRV_sum_right_le`: Kaimanovich--Vershik--Madiman inequality
  (`\label{ruzsa-calculus}` `\ref{rc-x}`).

## Source correspondence
- `main.tex`: `\eqref{ruzsa-def}`, `\eqref{cond-form}`,
  `\label{ruzsa-calculus}` (`\ref{rc-i}`, `\ref{rc-ii}`, `\ref{rc-v}`, `\ref{rc-vii}`,
  `\ref{rc-viii}`, `\ref{rc-ix}`, `\ref{rc-x}`).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section ProductPMFHelpers

variable {α β : Type*}

/-- Left marginal of `p.prod q` is `p`. -/
lemma map_fst_prod_pmf (p : PMF α) (q : PMF β) : (p.prod q).map Prod.fst = p := by
  classical
  refine PMF.ext fun a ↦ ?_
  simp only [PMF.map_apply, PMF.prod_apply]
  rw [tsum_prod', tsum_eq_single a (fun x hx ↦ by simp [hx.symm])]
  simp only [↓reduceIte, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]

/-- Right marginal of `p.prod q` is `q`. -/
lemma map_snd_prod_pmf (p : PMF α) (q : PMF β) : (p.prod q).map Prod.snd = q := by
  classical
  refine PMF.ext fun b ↦ ?_
  simp only [PMF.map_apply, PMF.prod_apply]
  rw [tsum_prod', tsum_comm (f := fun (x : α) (y : β) ↦ if b = y then p x * q y else 0),
    tsum_eq_single b (fun y hy ↦ by simp [hy.symm])]
  simp only [↓reduceIte, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- Membership in `(p.prod q).support`. -/
lemma mem_support_prod_pmf (p : PMF α) (q : PMF β) (ab : α × β) :
    ab ∈ (p.prod q).support ↔ ab.1 ∈ p.support ∧ ab.2 ∈ q.support := by
  rw [PMF.support_prod, Set.mem_prod]

end ProductPMFHelpers

section JointIndepHelpers

variable {Ω α β γ δ ι : Type*}

/-- If `A` is independent of `(B, C)` and `B` is independent of `C`, then `B` is independent of
`(A, C)`. -/
lemma indep_pair_of_indep_left {P : PMF Ω} {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (h1 : AreIndepRV P A (fun ω ↦ (B ω, C ω))) (h2 : AreIndepRV P B C) :
    AreIndepRV P B (fun ω ↦ (A ω, C ω)) := by
  classical
  rw [areIndepRV_def]
  refine PMF.ext fun ⟨b, ⟨a, c⟩⟩ ↦ ?_
  have hA := DFunLike.congr_fun h1 (a, (b, c))
  have hB := DFunLike.congr_fun h2 (b, c)
  have hACm : (P.map fun ω ↦ (A ω, C ω)) =
      (P.map fun ω ↦ (A ω, (B ω, C ω))).map fun t ↦ (t.1, t.2.2) := by
    rw [PMF.map_comp]; rfl
  rw [hACm, h1, h2]
  simp only [PMF.map_apply, PMF.prod_apply, Prod.mk.injEq] at hA hB
  simp only [PMF.prod_apply]
  rw [PMF.map_apply (fun t : α × β × γ ↦ (t.1, t.2.2))]
  simp only [PMF.prod_apply, Prod.mk.injEq]
  rw [tsum_prod', tsum_eq_single a (fun x hx ↦ by simp [hx.symm])]
  simp only [true_and]
  rw [tsum_prod', tsum_comm, tsum_eq_single c (fun v hv ↦ by simp [hv.symm])]
  simp only [↓reduceIte]
  simp_rw [← mul_assoc]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, (P.map B).tsum_coe, mul_one]
  rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, PMF.map_apply]
  simp only [Prod.mk.injEq]
  have hleft : (∑' ω : Ω, if b = B ω ∧ a = A ω ∧ c = C ω then P ω else 0) =
      ∑' ω : Ω, if a = A ω ∧ b = B ω ∧ c = C ω then P ω else 0 := by
    refine tsum_congr fun ω ↦ ?_
    by_cases h' : b = B ω ∧ a = A ω ∧ c = C ω
    · simp [h'.1, h'.2.1, h'.2.2]
    · have h'' : ¬ (a = A ω ∧ b = B ω ∧ c = C ω) :=
        fun h2' ↦ h' ⟨h2'.2.1, h2'.1, h2'.2.2⟩
      simp [h', h'']
  rw [hleft, hA, hB]
  ring

/-- If `A` is independent of `(B, C)` and `B` is independent of `C`, then `C` is independent of
`(A, B)`. -/
lemma indep_pair_of_indep_right {P : PMF Ω} {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (h1 : AreIndepRV P A (fun ω ↦ (B ω, C ω))) (h2 : AreIndepRV P B C) :
    AreIndepRV P C (fun ω ↦ (A ω, B ω)) := by
  have h1' : AreIndepRV P A (fun ω ↦ (C ω, B ω)) := by
    rw [show (fun ω ↦ (C ω, B ω)) = Prod.swap ∘ (fun ω ↦ (B ω, C ω)) from rfl]
    exact h1.comp id Prod.swap
  exact indep_pair_of_indep_left h1' h2.symm

/-- Law of a coordinate subset on `prodFinsetPMF hp`. -/
lemma prodFinsetPMF_map_restrict [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) (u : Finset ι) (fu : u → β) :
    ((prodFinsetPMF hp).map fun (f : ι → β) (k : u) ↦ f k.1) fu =
      ∏ k : u, p k.1 (fu k) := by
  classical
  let S : Finset (ι → β) :=
    (prodFinsetSupp hp).filter (fun f ↦ ∀ k : u, f k.1 = fu k)
  rw [PMF.map_apply, tsum_eq_sum (s := S) (L := .unconditional _) (by
    intro f hf
    by_cases hfu : fu = (fun k : u ↦ f k.1)
    · simp only [hfu, ↓reduceIte, prodFinsetPMF_def, PMF.ofFinset_apply]
      rw [Finset.mem_filter] at hf
      exact prodFinsetPMF_zero hp f fun hmem ↦
        hf ⟨hmem, fun k ↦ (congrFun hfu k).symm⟩
    · simp [hfu])]
  have hterm : ∀ f ∈ S,
      (if fu = (fun k : u ↦ f k.1) then (prodFinsetPMF hp) f else 0) =
        (∏ k : u, p k.1 (fu k)) *
          ∏ k ∈ Finset.univ \ u, p k (f k) := fun f hf ↦ by
    have hfu : ∀ k : u, f k.1 = fu k := (Finset.mem_filter.mp hf).2
    have hfu_eq : fu = (fun k : u ↦ f k.1) := funext fun k ↦ (hfu k).symm
    simp only [hfu_eq, ↓reduceIte, prodFinsetPMF_def, PMF.ofFinset_apply]
    have hsplit := (Finset.prod_sdiff (s₁ := u) (s₂ := Finset.univ)
      (Finset.subset_univ u) (f := fun i : ι ↦ p i (f i))).symm
    have hcoe : (∏ i ∈ u, p i (f i)) = ∏ k : u, p k.1 (f k.1) :=
      (Finset.prod_coe_sort u (fun i : ι ↦ p i (f i))).symm
    have hprod_u : (∏ k : u, p k.1 (f k.1)) = ∏ k : u, p k.1 (fu k) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [hfu k]
    rw [hsplit, hcoe, hprod_u, mul_comm]
  have hsum_eq : (∑ b ∈ S, @ite ℝ≥0∞ (fu = fun k : u ↦ b k.1) (Classical.propDecidable _)
      ((prodFinsetPMF hp) b) 0) =
      (∏ k : u, p k.1 (fu k)) * ∑ f ∈ S, ∏ k ∈ Finset.univ \ u, p k (f k) := by
    calc (∑ b ∈ S, @ite ℝ≥0∞ (fu = fun k : u ↦ b k.1) (Classical.propDecidable _)
            ((prodFinsetPMF hp) b) 0)
        = ∑ f ∈ S, (∏ k : u, p k.1 (fu k)) * ∏ k ∈ Finset.univ \ u, p k (f k) :=
          Finset.sum_congr rfl fun f hf ↦ by convert hterm f hf
      _ = (∏ k : u, p k.1 (fu k)) * ∑ f ∈ S, ∏ k ∈ Finset.univ \ u, p k (f k) :=
          (Finset.mul_sum _ _ _).symm
  refine hsum_eq.trans ?_
  by_cases hsupp : ∀ k : u, fu k ∈ (p k.1).support
  · have hsupp_fin : ∀ k : u, fu k ∈ (hp k.1).toFinset :=
      fun k ↦ (hp k.1).mem_toFinset.mpr (hsupp k)
    let e : (∀ k : {k : ι // k ∉ u}, (hp k.1).toFinset) ≃ S :=
      { toFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ u then fu ⟨i, hi⟩ else (g ⟨i, hi⟩).1, by
          simp only [S, Finset.mem_filter, prodFinsetSupp_def, Fintype.mem_piFinset]
          refine ⟨fun i ↦ ?_, fun k ↦ by simp [k.2]⟩
          split_ifs with hi
          · exact hsupp_fin ⟨i, hi⟩
          · exact (g ⟨i, hi⟩).2⟩
        invFun := fun f k ↦ ⟨f.1 k.1, by
          have hf1 := (Finset.mem_filter.mp f.2).1
          simp only [prodFinsetSupp_def, Fintype.mem_piFinset] at hf1
          exact hf1 k.1⟩
        left_inv := fun g ↦ funext fun k ↦ Subtype.ext (by simp [k.2])
        right_inv := fun f ↦ Subtype.ext (funext fun i ↦ by
          by_cases hi : i ∈ u
          · simp [hi, (Finset.mem_filter.mp f.2).2 ⟨i, hi⟩]
          · simp [hi]) }
    have hsum_equiv := Equiv.sum_comp e (fun f : S ↦ ∏ k ∈ Finset.univ \ u, p k (f.1 k))
    rw [← Finset.sum_coe_sort S, ← hsum_equiv]
    let eComp : {k : ι // k ∉ u} ≃ (Finset.univ \ u : Finset ι) :=
      { toFun := fun k ↦ ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        invFun := fun k ↦ ⟨k.1, (Finset.mem_sdiff.mp k.2).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hprod_eq : ∀ g : ∀ k : {k : ι // k ∉ u}, (hp k.1).toFinset,
        (∏ k ∈ Finset.univ \ u, p k ((e g).1 k)) =
          ∏ k : {k : ι // k ∉ u}, p k.1 (g k).1 := fun g ↦ by
      have hcoe := (Finset.prod_coe_sort (M := ℝ≥0∞) (Finset.univ \ u)
        (fun k : ι ↦ p k ((e g).1 k))).symm
      rw [hcoe, ← eComp.prod_comp (fun k : (Finset.univ \ u : Finset ι) ↦ p k.1 ((e g).1 k.1))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [e, eComp, k.2]
    simp_rw [hprod_eq]
    have hsum_one : ∑ g : ∀ k : {k : ι // k ∉ u}, (hp k.1).toFinset,
        ∏ k : {k : ι // k ∉ u}, p k.1 (g k).1 = 1 := by
      rw [(Fintype.prod_sum (fun (k : {k : ι // k ∉ u}) (b : (hp k.1).toFinset) ↦
        p k.1 b.1)).symm]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [Finset.sum_coe_sort (hp k.1).toFinset fun b ↦ p k.1 b,
        ← tsum_eq_sum (s := (hp k.1).toFinset) (L := .unconditional _) (fun b hb ↦
          (p k.1).apply_eq_zero_iff b |>.mpr fun hmem ↦ hb ((hp k.1).mem_toFinset.mpr hmem)),
        (p k.1).tsum_coe]
    rw [hsum_one, mul_one]
  · push Not at hsupp
    obtain ⟨k₀, hk₀⟩ := hsupp
    have h0 : p k₀.1 (fu k₀) = 0 := ((p k₀.1).apply_eq_zero_iff (fu k₀)).mpr hk₀
    rw [Finset.prod_eq_zero (Finset.mem_univ k₀) h0, zero_mul]

/-- In `prodFinsetPMF hp`, restrictions to disjoint coordinate subsets `s` and `t` are
independent. -/
theorem prodFinsetPMF_indep_disjoint [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) {s t : Finset ι} (hd : Disjoint s t) :
    AreIndepRV (prodFinsetPMF hp)
      (fun (f : ι → β) (i : s) ↦ f i.1) (fun (f : ι → β) (j : t) ↦ f j.1) := by
  classical
  rw [areIndepRV_def]
  refine PMF.ext fun ⟨fs, ft⟩ ↦ ?_
  let u := s ∪ t
  let fu : u → β := fun k ↦ if hk : k.1 ∈ s then fs ⟨k.1, hk⟩ else
    ft ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
  have hiff : ∀ f : ι → β,
      ((fs, ft) = ((fun i : s ↦ f i.1), (fun j : t ↦ f j.1))) ↔
        (fu = fun k : u ↦ f k.1) := fun f ↦ by
    refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
    · simp only [fu]
      split_ifs with hk
      · exact congrFun (Prod.mk.inj h).1 ⟨k.1, hk⟩
      · exact congrFun (Prod.mk.inj h).2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
    · have := congrFun h ⟨i.1, Finset.mem_union_left t i.2⟩
      simpa [fu, i.2] using this
    · have hnot : j.1 ∉ s := Finset.disjoint_right.mp hd j.2
      have := congrFun h ⟨j.1, Finset.mem_union_right s j.2⟩
      simpa [fu, hnot] using this
  have hleft : ((prodFinsetPMF hp).map fun f : ι → β ↦
      ((fun i : s ↦ f i.1), (fun j : t ↦ f j.1))) (fs, ft) =
      ((prodFinsetPMF hp).map fun f : ι → β ↦ (fun k : u ↦ f k.1)) fu := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun f ↦ ?_
    by_cases h' : (fs, ft) = ((fun i : s ↦ f i.1), (fun j : t ↦ f j.1))
    · simp [h', (hiff f).mp h']
    · have h'' : fu ≠ fun k : u ↦ f k.1 := fun heq ↦ h' ((hiff f).mpr heq)
      simp [h', h'']
  rw [hleft, PMF.prod_apply, prodFinsetPMF_map_restrict hp u fu,
    prodFinsetPMF_map_restrict hp s fs, prodFinsetPMF_map_restrict hp t ft]
  have hcoe_u : (∏ k : u, p k.1 (fu k)) =
      ∏ i ∈ u, if hi : i ∈ u then p i (fu ⟨i, hi⟩) else 1 := by
    simpa using Finset.prod_coe_sort u (fun i : ι ↦ if hi : i ∈ u then p i (fu ⟨i, hi⟩) else 1)
  have hcoe_s : (∏ k : s, p k.1 (fs k)) =
      ∏ i ∈ s, if hi : i ∈ s then p i (fs ⟨i, hi⟩) else 1 := by
    simpa using Finset.prod_coe_sort s (fun i : ι ↦ if hi : i ∈ s then p i (fs ⟨i, hi⟩) else 1)
  have hcoe_t : (∏ k : t, p k.1 (ft k)) =
      ∏ j ∈ t, if hj : j ∈ t then p j (ft ⟨j, hj⟩) else 1 := by
    simpa using Finset.prod_coe_sort t (fun j : ι ↦ if hj : j ∈ t then p j (ft ⟨j, hj⟩) else 1)
  rw [hcoe_u, hcoe_s, hcoe_t, Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiu : i ∈ u := Finset.mem_union_left t hi
    simp [fu, hi, hiu]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hju : j ∈ u := Finset.mem_union_right s hj
    simp [fu, Finset.disjoint_right.mp hd hj, hj, hju]

/-- In `prodFinsetPMF hp`, distinct coordinates `i ≠ j` are independent. -/
lemma prodFinsetPMF_indep_eval [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) {i j : ι} (hij : i ≠ j) :
    AreIndepRV (prodFinsetPMF hp) (fun (f : ι → β) ↦ f i) (fun (f : ι → β) ↦ f j) := by
  have hd : Disjoint ({i} : Finset ι) {j} := Finset.disjoint_singleton.mpr hij
  have h := prodFinsetPMF_indep_disjoint hp hd
  rw [show (fun f : ι → β ↦ f i) =
      (fun g : ({i} : Finset ι) → β ↦ g ⟨i, Finset.mem_singleton_self i⟩) ∘
        (fun (f : ι → β) (k : ({i} : Finset ι)) ↦ f k.1) from rfl,
    show (fun f : ι → β ↦ f j) =
      (fun g : ({j} : Finset ι) → β ↦ g ⟨j, Finset.mem_singleton_self j⟩) ∘
        (fun (f : ι → β) (k : ({j} : Finset ι)) ↦ f k.1) from rfl]
  exact h.comp _ _

/-- In `prodFinsetPMF hp`, coordinate `i` is independent of `(j, k)` when `i ≠ j` and `i ≠ k`. -/
lemma prodFinsetPMF_indep_eval_pair [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    AreIndepRV (prodFinsetPMF hp) (fun (f : ι → β) ↦ f i)
      (fun (f : ι → β) ↦ (f j, f k)) := by
  have hd : Disjoint ({i} : Finset ι) ({j, k} : Finset ι) := by
    simp [hij, hik]
  have h := prodFinsetPMF_indep_disjoint hp hd
  rw [show (fun f : ι → β ↦ f i) =
      (fun g : ({i} : Finset ι) → β ↦ g ⟨i, Finset.mem_singleton_self i⟩) ∘
        (fun (f : ι → β) (u : ({i} : Finset ι)) ↦ f u.1) from rfl,
    show (fun f : ι → β ↦ (f j, f k)) =
      (fun g : ({j, k} : Finset ι) → β ↦
        (g ⟨j, Finset.mem_insert_self j {k}⟩,
         g ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩)) ∘
        (fun (f : ι → β) (u : ({j, k} : Finset ι)) ↦ f u.1) from rfl]
  exact h.comp _ _

/-- In `prodFinsetPMF hp`, `(i, j)` is independent of `k` when `i ≠ k` and `j ≠ k`. -/
lemma prodFinsetPMF_indep_pair_eval [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    AreIndepRV (prodFinsetPMF hp) (fun (f : ι → β) ↦ (f i, f j))
      (fun (f : ι → β) ↦ f k) :=
  (prodFinsetPMF_indep_eval_pair hp hik.symm hjk.symm).symm

/-- In `prodFinsetPMF hp`, a function of `i₀ ∉ s` is independent of any function of `s`. -/
lemma prodFinsetPMF_indep_eval_finset [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) {i₀ : ι} {s : Finset ι} (hi₀ : i₀ ∉ s) (φ : β → γ)
    (ψ : (s → β) → δ) :
    AreIndepRV (prodFinsetPMF hp) (fun (f : ι → β) ↦ φ (f i₀))
      (fun (f : ι → β) ↦ ψ (fun j : s ↦ f j.1)) := by
  have hd : Disjoint ({i₀} : Finset ι) s := Finset.disjoint_singleton_left.mpr hi₀
  have h := prodFinsetPMF_indep_disjoint hp hd
  rw [show (fun f : ι → β ↦ φ (f i₀)) =
      (fun g : ({i₀} : Finset ι) → β ↦ φ (g ⟨i₀, Finset.mem_singleton_self i₀⟩)) ∘
        (fun (f : ι → β) (u : ({i₀} : Finset ι)) ↦ f u.1) from rfl,
    show (fun f : ι → β ↦ ψ (fun j : s ↦ f j.1)) =
      ψ ∘ (fun (f : ι → β) (j : s) ↦ f j.1) from rfl]
  exact h.comp _ _

/-- From `AreJointlyIndepRV P Y`, a coordinate `i₀ ∉ s` is independent of any function of
`(Y j)_{j ∈ s}`. -/
lemma AreJointlyIndepRV.indep_eval_finset [Fintype ι] {P : PMF Ω}
    (hP : IsFinSupp P) {Y : ι → Ω → β} (hY : AreJointlyIndepRV P Y)
    {i₀ : ι} {s : Finset ι} (hi₀ : i₀ ∉ s) (φ : β → γ) (ψ : (s → β) → δ) :
    AreIndepRV P (fun ω ↦ φ (Y i₀ ω)) (fun ω ↦ ψ (fun j : s ↦ Y j.1 ω)) := by
  classical
  let ps : ι → PMF β := fun i ↦ P.map (Y i)
  have hps : ∀ i, IsFinSupp (ps i) := fun i ↦ hP.map (Y i)
  have hmap_eq : (P.map fun ω i ↦ Y i ω) = prodFinsetPMF hps := by
    refine PMF.ext fun f ↦ ?_
    rw [hY f, prodFinsetPMF_def, PMF.ofFinset_apply]
  have h1 := prodFinsetPMF_indep_eval_finset hps hi₀ φ ψ
  rw [areIndepRV_def]
  have hc1 : (P.map fun ω ↦ (φ (Y i₀ ω), ψ (fun j : s ↦ Y j.1 ω))) =
      ((P.map fun ω i ↦ Y i ω).map fun f : ι → β ↦ (φ (f i₀), ψ (fun j : s ↦ f j.1))) := by
    rw [PMF.map_comp]; rfl
  have hc2 : P.map (fun ω ↦ φ (Y i₀ ω)) =
      (P.map fun ω i ↦ Y i ω).map (fun f : ι → β ↦ φ (f i₀)) := by
    rw [PMF.map_comp]; rfl
  have hc3 : P.map (fun ω ↦ ψ (fun j : s ↦ Y j.1 ω)) =
      (P.map fun ω i ↦ Y i ω).map (fun f : ι → β ↦ ψ (fun j : s ↦ f j.1)) := by
    rw [PMF.map_comp]; rfl
  rw [hc1, hc2, hc3, hmap_eq]
  exact h1

end JointIndepHelpers

section BasicRuzsa

variable {G : Type*} [AddCommGroup G]

/-- Entropic Ruzsa distance `\eqref{ruzsa-def}` between two `G`-valued probability
distributions:
$\mathrm{d}[p; q] := \mathbf{H}[\tilde{X} + \tilde{Y}] -
\frac{1}{2}\mathbf{H}[\tilde{X}] - \frac{1}{2}\mathbf{H}[\tilde{Y}]$,
where $(\tilde{X}, \tilde{Y}) \sim p \otimes q$. -/
noncomputable def ruzsaDistPMF (p q : PMF G) : ℝ :=
  entropyPMF ((p.prod q).map fun x ↦ x.1 + x.2) -
    (1 / 2 : ℝ) * entropyPMF p - (1 / 2 : ℝ) * entropyPMF q

/-- Definitional unfolding of `ruzsaDistPMF`. -/
theorem ruzsaDistPMF_def (p q : PMF G) :
    ruzsaDistPMF p q =
      entropyPMF ((p.prod q).map fun x ↦ x.1 + x.2) -
        (1 / 2 : ℝ) * entropyPMF p - (1 / 2 : ℝ) * entropyPMF q :=
  rfl

/-- Entropic Ruzsa distance `\eqref{ruzsa-def}` between two `G`-valued random variables `X` and `Y`
(possibly defined on different sample spaces `(Ω₁, P₁)` and `(Ω₂, P₂)`). -/
noncomputable def ruzsaDistRV {Ω₁ Ω₂ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (Y : Ω₂ → G) : ℝ :=
  ruzsaDistPMF (P₁.map X) (P₂.map Y)

/-- Definitional unfolding of `ruzsaDistRV`. -/
theorem ruzsaDistRV_def {Ω₁ Ω₂ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (Y : Ω₂ → G) :
    ruzsaDistRV P₁ X P₂ Y = ruzsaDistPMF (P₁.map X) (P₂.map Y) :=
  rfl

/-- Symmetry of entropic Ruzsa distance (`\label{ruzsa-calculus}` `\ref{rc-i}`). -/
theorem ruzsaDistPMF_comm (p q : PMF G) : ruzsaDistPMF p q = ruzsaDistPMF q p := by
  have hprod : (p.prod q).map Prod.swap = q.prod p := by
    refine PMF.ext fun ⟨y, x⟩ ↦ ?_
    simp only [PMF.map_apply, PMF.prod_apply]
    rw [tsum_eq_single (x, y)]
    · simp [mul_comm]
    · intro ab hab
      have hne : (y, x) ≠ ab.swap := fun h ↦ hab (Prod.ext (congrArg Prod.snd h).symm
        (congrArg Prod.fst h).symm)
      simp [hne]
  have hsum : ((p.prod q).map fun x ↦ x.1 + x.2) = (q.prod p).map fun x ↦ x.1 + x.2 := by
    rw [← hprod, PMF.map_comp]
    congr 1
    ext ⟨x, y⟩
    simp [add_comm]
  rw [ruzsaDistPMF, ruzsaDistPMF, hsum]
  ring

/-- Symmetry of `ruzsaDistRV` (`\label{ruzsa-calculus}` `\ref{rc-i}`). -/
theorem ruzsaDistRV_comm {Ω₁ Ω₂ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (Y : Ω₂ → G) :
    ruzsaDistRV P₁ X P₂ Y = ruzsaDistRV P₂ Y P₁ X :=
  ruzsaDistPMF_comm _ _

/-- Equal pushforward laws yield equal `ruzsaDistRV`. -/
lemma ruzsaDistRV_eq_of_map_eq {Ω₁ Ω₂ Ω₁' Ω₂' : Type*}
    {P₁ : PMF Ω₁} {X₁ : Ω₁ → G} {P₂ : PMF Ω₂} {Y₂ : Ω₂ → G}
    {P₁' : PMF Ω₁'} {X₁' : Ω₁' → G} {P₂' : PMF Ω₂'} {Y₂' : Ω₂' → G}
    (hX : P₁.map X₁ = P₁'.map X₁') (hY : P₂.map Y₂ = P₂'.map Y₂') :
    ruzsaDistRV P₁ X₁ P₂ Y₂ = ruzsaDistRV P₁' X₁' P₂' Y₂' := by
  rw [ruzsaDistRV, ruzsaDistRV, hX, hY]

/-- When `X` and `Y` are independent on `(Ω, P)`, `ruzsaDistRV P X P Y` simplifies directly to
$\mathbf{H}[X + Y] - \frac{1}{2}\mathbf{H}[X] - \frac{1}{2}\mathbf{H}[Y]$. -/
lemma ruzsaDistRV_eq_of_indep {Ω : Type*} {P : PMF Ω} {X Y : Ω → G}
    (h : AreIndepRV P X Y) :
    ruzsaDistRV P X P Y =
      entropyRV P (fun ω ↦ X ω + Y ω) -
        (1 / 2 : ℝ) * entropyRV P X - (1 / 2 : ℝ) * entropyRV P Y := by
  rw [ruzsaDistRV, ruzsaDistPMF, ← h, PMF.map_comp]
  rfl

/-- Negation preserves finite support of a `PMF G`. -/
lemma isFinSupp_map_neg_iff (p : PMF G) : IsFinSupp (p.map Neg.neg) ↔ IsFinSupp p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map Neg.neg⟩
  have h1 : (p.map Neg.neg).map Neg.neg = p := by
    rw [PMF.map_comp]
    have hid : (Neg.neg ∘ Neg.neg : G → G) = id := funext neg_neg
    rw [hid, PMF.map_id]
  rw [← h1]
  exact h.map Neg.neg

/-- Negating a `G`-valued distribution preserves `entropyPMF`. -/
@[simp] theorem entropyPMF_map_neg (p : PMF G) : entropyPMF (p.map Neg.neg) = entropyPMF p := by
  by_cases hp : IsFinSupp p
  · exact entropyPMF_map_of_injOn hp neg_injective.injOn
  · have hnp : ¬ IsFinSupp (p.map Neg.neg) := fun h ↦ hp ((isFinSupp_map_neg_iff p).mp h)
    simp [entropyPMF_def, hp, hnp]

/-- Negating a `G`-valued random variable preserves `entropyRV`. -/
@[simp] theorem entropyRV_neg {Ω : Type*} (P : PMF Ω) (X : Ω → G) :
    entropyRV P (fun ω ↦ -X ω) = entropyRV P X := by
  rw [entropyRV_def, show (fun ω ↦ -X ω) = Neg.neg ∘ X from rfl, ← PMF.map_comp,
    entropyPMF_map_neg, ← entropyRV_def]

/-- $\mathbf{H}[X - Y] = \mathbf{H}[Y - X]$ for arbitrary random variables `X, Y` on `(Ω, P)`. -/
lemma entropyRV_sub_comm {Ω : Type*} (P : PMF Ω) (X Y : Ω → G) :
    entropyRV P (fun ω ↦ X ω - Y ω) = entropyRV P (fun ω ↦ Y ω - X ω) := by
  rw [← entropyRV_neg P (fun ω ↦ X ω - Y ω)]
  congr 1
  ext ω
  simp [neg_sub]

/-- Simultaneous negation of both arguments preserves `ruzsaDistPMF`. -/
lemma ruzsaDistPMF_neg_both (p q : PMF G) :
    ruzsaDistPMF (p.map Neg.neg) (q.map Neg.neg) = ruzsaDistPMF p q := by
  classical
  have hprod : (p.map Neg.neg).prod (q.map Neg.neg) =
      (p.prod q).map (Prod.map Neg.neg Neg.neg) := by
    refine PMF.ext fun ⟨a, b⟩ ↦ ?_
    simp only [PMF.prod_apply, PMF.map_apply]
    rw [tsum_eq_single (-a, -b)]
    · rw [tsum_eq_single (-a) (fun x hx ↦ by
          have hne : a ≠ -x := fun h ↦ hx (by rw [h, neg_neg])
          simp [hne]),
        tsum_eq_single (-b) (fun y hy ↦ by
          have hne : b ≠ -y := fun h ↦ hy (by rw [h, neg_neg])
          simp [hne])]
      simp
    · intro ⟨x, y⟩ hxy
      have hne : (a, b) ≠ (-x, -y) := fun h ↦ hxy (Prod.ext
        (by have h1 := (Prod.mk.inj h).1; rw [h1, neg_neg])
        (by have h2 := (Prod.mk.inj h).2; rw [h2, neg_neg]))
      simp [hne]
  have hsum : ((p.map Neg.neg).prod (q.map Neg.neg)).map (fun x ↦ x.1 + x.2) =
      ((p.prod q).map fun x ↦ x.1 + x.2).map Neg.neg := by
    rw [hprod, PMF.map_comp, PMF.map_comp]
    congr 1
    ext ⟨x, y⟩
    simp [neg_add_rev, add_comm]
  rw [ruzsaDistPMF, ruzsaDistPMF, hsum, entropyPMF_map_neg, entropyPMF_map_neg,
    entropyPMF_map_neg]

/-- Simultaneous negation of both random variables preserves `ruzsaDistRV`. -/
lemma ruzsaDistRV_neg_both {Ω₁ Ω₂ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (Y : Ω₂ → G) :
    ruzsaDistRV P₁ (fun ω ↦ -X ω) P₂ (fun ω ↦ -Y ω) = ruzsaDistRV P₁ X P₂ Y := by
  rw [ruzsaDistRV, ruzsaDistRV,
    show (fun ω ↦ -X ω) = Neg.neg ∘ X from rfl,
    show (fun ω ↦ -Y ω) = Neg.neg ∘ Y from rfl,
    ← PMF.map_comp, ← PMF.map_comp, ruzsaDistPMF_neg_both]

/-- $\mathrm{d}[X; -Y] = \mathrm{d}[-X; Y]$. -/
lemma ruzsaDistRV_neg_comm {Ω₁ Ω₂ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (Y : Ω₂ → G) :
    ruzsaDistRV P₁ X P₂ (fun ω ↦ -Y ω) = ruzsaDistRV P₁ (fun ω ↦ -X ω) P₂ Y := by
  rw [← ruzsaDistRV_neg_both P₁ X P₂ (fun ω ↦ -Y ω)]
  congr 1
  ext ω
  simp

/-- Ruzsa distance to a point mass `PMF.pure a` equals $\frac{1}{2}\mathbf{H}[p]$. -/
@[simp] theorem ruzsaDistPMF_pure_right (p : PMF G) (a : G) :
    ruzsaDistPMF p (PMF.pure a) = (1 / 2 : ℝ) * entropyPMF p := by
  classical
  have hsum : ((p.prod (PMF.pure a)).map fun x ↦ x.1 + x.2) = p.map (· + a) := by
    refine PMF.ext fun z ↦ ?_
    simp only [PMF.map_apply, PMF.prod_apply, PMF.pure_apply]
    rw [tsum_prod']
    refine tsum_congr fun x ↦ ?_
    rw [tsum_eq_single a (fun y hy ↦ by simp [hy])]
    simp
  have hent : entropyPMF (p.map (· + a)) = entropyPMF p := by
    by_cases hp : IsFinSupp p
    · exact entropyPMF_map_of_injOn hp (add_left_injective a).injOn
    · have hnp : ¬ IsFinSupp (p.map (· + a)) := fun h ↦ by
        have h1 : (p.map (· + a)).map (· + (-a)) = p := by
          rw [PMF.map_comp]
          have hid : ((· + (-a)) ∘ (· + a) : G → G) = id := funext fun x ↦ add_neg_cancel_right x a
          rw [hid, PMF.map_id]
        exact hp (h1 ▸ h.map _)
      simp [entropyPMF_def, hp, hnp]
  rw [ruzsaDistPMF, hsum, hent, entropyPMF_pure]
  ring

/-- Uniform distribution $U_H$ on a finite additive subgroup $H \le G$. -/
noncomputable def uniformSubgroupPMF (H : AddSubgroup G) [Finite H] : PMF G :=
  (@PMF.uniformFintype H (Fintype.ofFinite H) ⟨0⟩).map Subtype.val

/-- Definitional unfolding of `uniformSubgroupPMF`. -/
theorem uniformSubgroupPMF_def (H : AddSubgroup G) [Finite H] :
    uniformSubgroupPMF H = (@PMF.uniformFintype H (Fintype.ofFinite H) ⟨0⟩).map Subtype.val :=
  rfl

/-- `uniformSubgroupPMF H` has finite support. -/
lemma isFinSupp_uniformSubgroupPMF (H : AddSubgroup G) [Finite H] :
    IsFinSupp (uniformSubgroupPMF H) := by
  let : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨0⟩
  exact (isFinSupp_of_finite (PMF.uniformFintype H)).map Subtype.val

/-- $\mathbf{H}[U_H] = \log |H|$. -/
theorem entropyPMF_uniformSubgroupPMF (H : AddSubgroup G) [Finite H] :
    entropyPMF (uniformSubgroupPMF H) = Real.log (Nat.card H) := by
  let : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨0⟩
  have hinj : Set.InjOn (Subtype.val : H → G) (PMF.uniformFintype H).support :=
    Subtype.val_injective.injOn
  rw [uniformSubgroupPMF, entropyPMF_map_of_injOn (isFinSupp_of_finite _) hinj,
    entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp)]
  have hcard_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  simp [PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv, Nat.card_eq_fintype_card]

/-- $U_H$ is invariant under negation: $-U_H = U_H$. -/
lemma uniformSubgroupPMF_map_neg (H : AddSubgroup G) [Finite H] :
    (uniformSubgroupPMF H).map Neg.neg = uniformSubgroupPMF H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨0⟩
  refine PMF.ext fun x ↦ ?_
  simp only [uniformSubgroupPMF, PMF.map_apply, PMF.uniformFintype_apply]
  rw [tsum_eq_single (-x) (fun y hy ↦ by
      have hne : x ≠ -y := fun h ↦ hy (by rw [h, neg_neg])
      simp [hne]),
    tsum_fintype, tsum_fintype]
  simp only [neg_neg, ↓reduceIte]
  refine Fintype.sum_equiv (Equiv.neg H)
    (fun h : H ↦ if -x = h.1 then (Fintype.card H : ℝ≥0∞)⁻¹ else 0)
    (fun h : H ↦ if x = h.1 then (Fintype.card H : ℝ≥0∞)⁻¹ else 0) fun h ↦ ?_
  by_cases hh : -x = h.1
  · have hh' : x = (-h).1 := by simp [← hh]
    simp only [Equiv.neg_apply, AddSubgroup.coe_neg, neg_neg, hh', ↓reduceIte]
  · have hh'' : x ≠ -h.1 := fun h1 ↦ hh (by simp [h1])
    simp only [Equiv.neg_apply, AddSubgroup.coe_neg, hh, hh'', ↓reduceIte]

/-- $\mathrm{d}[U_H; U_H] = 0$ for any finite subgroup $H \le G$. -/
@[simp] theorem ruzsaDistPMF_uniformSubgroupPMF_self (H : AddSubgroup G) [Finite H] :
    ruzsaDistPMF (uniformSubgroupPMF H) (uniformSubgroupPMF H) = 0 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨0⟩
  have hprod_unif : (PMF.uniformFintype H).prod (PMF.uniformFintype H) =
      PMF.uniformFintype (H × H) := by
    refine PMF.ext fun p ↦ ?_
    simp [PMF.prod_apply, PMF.uniformFintype_apply, ENNReal.mul_inv]
  have hprod_map : (uniformSubgroupPMF H).prod (uniformSubgroupPMF H) =
      (PMF.uniformFintype (H × H)).map (Prod.map Subtype.val Subtype.val) := by
    rw [← hprod_unif]
    refine PMF.ext fun ⟨a, b⟩ ↦ ?_
    simp only [uniformSubgroupPMF, PMF.prod_apply, PMF.map_apply, PMF.uniformFintype_apply]
    rw [tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    by_cases ha : a = h₁.1 <;> by_cases hb : b = h₂.1 <;> simp [ha, hb]
  have hconv : ((uniformSubgroupPMF H).prod (uniformSubgroupPMF H)).map (fun x ↦ x.1 + x.2) =
      uniformSubgroupPMF H := by
    rw [hprod_map, PMF.map_comp]
    refine PMF.ext fun x ↦ ?_
    simp only [uniformSubgroupPMF, PMF.map_apply, PMF.uniformFintype_apply]
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    by_cases hxH : x ∈ H
    · let hx : H := ⟨x, hxH⟩
      have hrhs : (∑ h : H, if x = h.1 then (Fintype.card H : ℝ≥0∞)⁻¹ else 0) =
          (Fintype.card H : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_eq_single hx]
        · simp [hx]
        · intro h _ hne
          have hne' : x ≠ h.1 := fun h1 ↦ hne (Subtype.ext h1.symm)
          simp [hne']
        · intro habs; exact absurd (Finset.mem_univ hx) habs
      rw [hrhs]
      have hlhs : (∑ h₁ : H, ∑ h₂ : H,
          if x = h₁.1 + h₂.1 then (Fintype.card (H × H) : ℝ≥0∞)⁻¹ else 0) =
          ∑ _h₁ : H, (Fintype.card (H × H) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        let hd : H := ⟨x - h₁.1, H.sub_mem hxH h₁.2⟩
        rw [Finset.sum_eq_single hd]
        · simp [hd]
        · intro h₂ _ hne
          have hne' : x ≠ h₁.1 + h₂.1 := fun h1 ↦ hne (Subtype.ext (eq_sub_of_add_eq' h1.symm))
          simp [hne']
        · intro habs; exact absurd (Finset.mem_univ hd) habs
      dsimp only [Function.comp_apply, Prod.map_apply]
      rw [hlhs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    · have hrhs : (∑ h : H, if x = h.1 then (Fintype.card H : ℝ≥0∞)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        have hne : x ≠ h.1 := fun h1 ↦ hxH (h1 ▸ h.2)
        simp [hne]
      rw [hrhs]
      refine Finset.sum_eq_zero fun h₁ _ ↦ Finset.sum_eq_zero fun h₂ _ ↦ ?_
      have hne : x ≠ h₁.1 + h₂.1 := fun h1 ↦ hxH (h1 ▸ H.add_mem h₁.2 h₂.2)
      simp [hne]
  rw [ruzsaDistPMF, hconv]
  ring

/-- Partially conditional Ruzsa distance `\eqref{cond-form}`:
$\mathrm{d}[X; Y \mid W] := \sum_{w \in \mathrm{supp}(p_W)} p_W(w)\,
\mathrm{d}[X; (Y \mid W = w)]$. -/
noncomputable def condRuzsaDistRV {Ω₁ Ω₂ γ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) (W : Ω₂ → γ) : ℝ :=
  ∑ w ∈ (hP₂.map W).toFinset,
    @dite ℝ (∃ ω ∈ W ⁻¹' {w}, ω ∈ P₂.support) (Classical.propDecidable _)
      (fun hw ↦ ((P₂.map W) w).toReal *
        ruzsaDistPMF (P₁.map X) ((P₂.filter (W ⁻¹' {w}) hw).map Y))
      (fun _ ↦ 0)

/-- Definitional unfolding of `condRuzsaDistRV`. -/
theorem condRuzsaDistRV_def {Ω₁ Ω₂ γ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) (W : Ω₂ → γ) :
    condRuzsaDistRV P₁ X P₂ hP₂ Y W =
      ∑ w ∈ (hP₂.map W).toFinset,
        @dite ℝ (∃ ω ∈ W ⁻¹' {w}, ω ∈ P₂.support) (Classical.propDecidable _)
          (fun hw ↦ ((P₂.map W) w).toReal *
            ruzsaDistPMF (P₁.map X) ((P₂.filter (W ⁻¹' {w}) hw).map Y))
          (fun _ ↦ 0) :=
  rfl

/-- Equal pushforward laws yield equal `condRuzsaDistRV`. -/
lemma condRuzsaDistRV_eq_of_map_eq {Ω₁ Ω₂ Ω₁' Ω₂' γ : Type*}
    {P₁ : PMF Ω₁} {X₁ : Ω₁ → G} {P₂ : PMF Ω₂} {hP₂ : IsFinSupp P₂}
    {Y₂ : Ω₂ → G} {W₂ : Ω₂ → γ}
    {P₁' : PMF Ω₁'} {X₁' : Ω₁' → G} {P₂' : PMF Ω₂'} {hP₂' : IsFinSupp P₂'}
    {Y₂' : Ω₂' → G} {W₂' : Ω₂' → γ}
    (hX : P₁.map X₁ = P₁'.map X₁')
    (hYW : (P₂.map fun ω ↦ (Y₂ ω, W₂ ω)) = (P₂'.map fun ω ↦ (Y₂' ω, W₂' ω))) :
    condRuzsaDistRV P₁ X₁ P₂ hP₂ Y₂ W₂ = condRuzsaDistRV P₁' X₁' P₂' hP₂' Y₂' W₂' := by
  classical
  have hW : P₂.map W₂ = P₂'.map W₂' := by
    have := congrArg (PMF.map Prod.snd) hYW
    simpa [PMF.map_comp, Function.comp_def] using this
  have hfin : (hP₂.map W₂).toFinset = (hP₂'.map W₂').toFinset := by
    ext w; simp [hW]
  rw [condRuzsaDistRV, condRuzsaDistRV, hfin, hX]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw0 : (P₂'.map W₂') w ≠ 0 :=
    ((P₂'.map W₂').mem_support_iff w).mp ((hP₂'.map W₂').mem_toFinset.mp hw)
  obtain ⟨ω₂', hω₂', hW₂'⟩ := (PMF.mem_support_map_iff W₂' P₂' w).1
    (((P₂'.map W₂').mem_support_iff w).2 hw0)
  have hw0' : (P₂.map W₂) w ≠ 0 := hW.symm ▸ hw0
  obtain ⟨ω₂, hω₂, hW₂⟩ := (PMF.mem_support_map_iff W₂ P₂ w).1
    (((P₂.map W₂).mem_support_iff w).2 hw0')
  have hne1 : ∃ ω ∈ W₂ ⁻¹' {w}, ω ∈ P₂.support := ⟨ω₂, hW₂, hω₂⟩
  have hne2 : ∃ ω ∈ W₂' ⁻¹' {w}, ω ∈ P₂'.support := ⟨ω₂', hW₂', hω₂'⟩
  simp only [hne1, hne2, ↓reduceDIte, hW]
  congr 2
  refine PMF.ext fun y ↦ ?_
  simp only [PMF.map_apply, PMF.filter_apply]
  have hlhs : (∑' ω : Ω₂, if y = Y₂ ω then
      (W₂ ⁻¹' {w}).indicator (⇑P₂) ω * (∑' a : Ω₂, (W₂ ⁻¹' {w}).indicator (⇑P₂) a)⁻¹ else 0) =
      ((P₂.map fun ω ↦ (Y₂ ω, W₂ ω)) (y, w)) * ((P₂.map W₂) w)⁻¹ := by
    rw [PMF.map_apply (fun ω ↦ (Y₂ ω, W₂ ω)), PMF.map_apply W₂, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    by_cases hy : y = Y₂ ω <;> by_cases hw_mem : ω ∈ W₂ ⁻¹' {w}
    · have hw_eq : w = W₂ ω := hw_mem.symm
      rw [Set.indicator_of_mem hw_mem]
      simp only [hy, ↓reduceIte, hw_eq]
      congr 2
      refine tsum_congr fun a ↦ ?_
      by_cases ha : W₂ ω = W₂ a <;> simp [Set.mem_preimage, Set.mem_singleton_iff, ha, eq_comm]
    · have hw_ne : w ≠ W₂ ω := fun heq ↦ hw_mem heq.symm
      rw [Set.indicator_of_notMem hw_mem]
      simp [hy, hw_ne]
    · simp [hy]
    · simp [hy]
  have hrhs : (∑' ω : Ω₂', if y = Y₂' ω then
      (W₂' ⁻¹' {w}).indicator (⇑P₂') ω * (∑' a : Ω₂', (W₂' ⁻¹' {w}).indicator (⇑P₂') a)⁻¹ else 0) =
      ((P₂'.map fun ω ↦ (Y₂' ω, W₂' ω)) (y, w)) * ((P₂'.map W₂') w)⁻¹ := by
    rw [PMF.map_apply (fun ω ↦ (Y₂' ω, W₂' ω)), PMF.map_apply W₂', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    by_cases hy : y = Y₂' ω <;> by_cases hw_mem : ω ∈ W₂' ⁻¹' {w}
    · have hw_eq : w = W₂' ω := hw_mem.symm
      rw [Set.indicator_of_mem hw_mem]
      simp only [hy, ↓reduceIte, hw_eq]
      congr 2
      refine tsum_congr fun a ↦ ?_
      by_cases ha : W₂' ω = W₂' a <;> simp [Set.mem_preimage, Set.mem_singleton_iff, ha, eq_comm]
    · have hw_ne : w ≠ W₂' ω := fun heq ↦ hw_mem heq.symm
      rw [Set.indicator_of_notMem hw_mem]
      simp [hy, hw_ne]
    · simp [hy]
    · simp [hy]
  rw [hlhs, hrhs, hYW, hW]

/-- Conditioning `ruzsaDistRV` on a constant variable gives unconditional `ruzsaDistRV`. -/
@[simp] theorem condRuzsaDistRV_const {Ω₁ Ω₂ γ : Type*} (P₁ : PMF Ω₁) (X : Ω₁ → G)
    (P₂ : PMF Ω₂) (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) (c : γ) :
    condRuzsaDistRV P₁ X P₂ hP₂ Y (fun _ : Ω₂ ↦ c) = ruzsaDistRV P₁ X P₂ Y := by
  classical
  have hmapW : P₂.map (fun _ : Ω₂ ↦ c) = PMF.pure c := by
    refine PMF.ext fun w ↦ ?_
    simp only [PMF.map_apply, PMF.pure_apply]
    by_cases hw : w = c
    · simp [hw, P₂.tsum_coe]
    · simp [hw]
  have hfin : (hP₂.map (fun _ : Ω₂ ↦ c)).toFinset = {c} := by
    ext w; simp [hmapW]
  obtain ⟨ω₀, hω₀⟩ := P₂.support_nonempty
  have hne : ∃ ω ∈ (fun _ : Ω₂ ↦ c) ⁻¹' {c}, ω ∈ P₂.support := ⟨ω₀, rfl, hω₀⟩
  have hfilt : P₂.filter ((fun _ : Ω₂ ↦ c) ⁻¹' {c}) hne = P₂ := by
    refine PMF.ext fun ω ↦ ?_
    have huniv : ((fun _ : Ω₂ ↦ c) ⁻¹' {c}) = (Set.univ : Set Ω₂) := by
      ext x; simp
    simp [PMF.filter_apply, huniv, P₂.tsum_coe]
  rw [condRuzsaDistRV, hfin, Finset.sum_singleton]
  simp only [hne, ↓reduceDIte, hmapW, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hfilt]
  rfl

end BasicRuzsa

section AppendixA

variable {G : Type*} [AddCommGroup G]

/-- Subadditivity lower bound (`\label{ruzsa-calculus}` `\ref{rc-ii}`, plus sign):
$\max(\mathbf{H}[X], \mathbf{H}[Y]) - \mathbf{I}[X:Y] \le \mathbf{H}[X + Y]$. -/
theorem max_entropyRV_sub_mutualInfoRV_le_entropyRV_add {Ω : Type*} {P : PMF Ω}
    (hP : IsFinSupp P) (X Y : Ω → G) :
    max (entropyRV P X) (entropyRV P Y) - mutualInfoRV P X Y ≤
      entropyRV P (fun ω ↦ X ω + Y ω) := by
  have h1 : entropyRV P X - mutualInfoRV P X Y = condEntropyRV P X Y := by
    rw [mutualInfoRV_def, condEntropyRV_def]; ring
  have h2 : entropyRV P Y - mutualInfoRV P X Y = condEntropyRV P Y X := by
    rw [mutualInfoRV_def, condEntropyRV_def]
    have hswap : entropyRV P (fun ω ↦ (Y ω, X ω)) = entropyRV P (fun ω ↦ (X ω, Y ω)) := by
      rw [show (fun ω ↦ (Y ω, X ω)) =
        (⇑(Equiv.prodComm G G)) ∘ (fun ω ↦ (X ω, Y ω)) from rfl]
      exact entropyRV_comp_of_injOn P hP (Equiv.prodComm G G).injective.injOn
    rw [hswap]; ring
  have hX : condEntropyRV P X Y ≤ entropyRV P (fun ω ↦ X ω + Y ω) := by
    have hinj : condEntropyRV P X Y = condEntropyRV P (fun ω ↦ X ω + Y ω) Y := by
      rw [condEntropyRV_def, condEntropyRV_def]
      congr 1
      have hbij : (fun ω ↦ (X ω + Y ω, Y ω)) =
          (fun p : G × G ↦ (p.1 + p.2, p.2)) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
      rw [hbij]
      exact (entropyRV_comp_of_injOn P hP fun a _ b _ hab ↦
        Prod.ext (add_right_cancel ((Prod.mk.inj hab).1.trans
          (congrArg (b.1 + ·) (Prod.mk.inj hab).2.symm))) (Prod.mk.inj hab).2).symm
    rw [hinj]
    exact condEntropyRV_le_entropyRV_of_isFinSupp hP _ _
  have hY : condEntropyRV P Y X ≤ entropyRV P (fun ω ↦ X ω + Y ω) := by
    have hinj : condEntropyRV P Y X = condEntropyRV P (fun ω ↦ X ω + Y ω) X := by
      rw [condEntropyRV_def, condEntropyRV_def]
      congr 1
      have hbij : (fun ω ↦ (X ω + Y ω, X ω)) =
          (fun p : G × G ↦ (p.2 + p.1, p.2)) ∘ (fun ω ↦ (Y ω, X ω)) := rfl
      rw [hbij]
      exact (entropyRV_comp_of_injOn P hP fun a _ b _ hab ↦
        Prod.ext (add_left_cancel ((Prod.mk.inj hab).1.trans
          (congrArg (· + b.1) (Prod.mk.inj hab).2.symm))) (Prod.mk.inj hab).2).symm
    rw [hinj]
    exact condEntropyRV_le_entropyRV_of_isFinSupp hP _ _
  rw [sub_le_iff_le_add, max_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Subadditivity lower bound (`\label{ruzsa-calculus}` `\ref{rc-ii}`, minus sign):
$\max(\mathbf{H}[X], \mathbf{H}[Y]) - \mathbf{I}[X:Y] \le \mathbf{H}[X - Y]$. -/
theorem max_entropyRV_sub_mutualInfoRV_le_entropyRV_sub {Ω : Type*} {P : PMF Ω}
    (hP : IsFinSupp P) (X Y : Ω → G) :
    max (entropyRV P X) (entropyRV P Y) - mutualInfoRV P X Y ≤
      entropyRV P (fun ω ↦ X ω - Y ω) := by
  have hmi : mutualInfoRV P X (fun ω ↦ -Y ω) = mutualInfoRV P X Y := by
    rw [mutualInfoRV_def, mutualInfoRV_def, entropyRV_neg]
    congr 1
    have hbij : (fun ω ↦ (X ω, -Y ω)) = (Prod.map id Neg.neg) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hbij]
    exact entropyRV_comp_of_injOn P hP (Function.Injective.prodMap Function.injective_id
      neg_injective).injOn
  have h := max_entropyRV_sub_mutualInfoRV_le_entropyRV_add hP X (fun ω ↦ -Y ω)
  simpa [entropyRV_neg, hmi, sub_eq_add_neg] using h

/-- For independent `X, Y`, $\max(\mathbf{H}[X], \mathbf{H}[Y]) \le \mathbf{H}[X + Y]$
(`\label{ruzsa-calculus}` `\ref{rc-ii}`). -/
lemma entropyRV_le_entropyRV_add_of_indep {Ω : Type*} {P : PMF Ω} (hP : IsFinSupp P)
    {X Y : Ω → G} (hind : AreIndepRV P X Y) :
    max (entropyRV P X) (entropyRV P Y) ≤ entropyRV P (fun ω ↦ X ω + Y ω) := by
  have h := max_entropyRV_sub_mutualInfoRV_le_entropyRV_add hP X Y
  rwa [hind.mutualInfoRV_eq_zero hP, sub_zero] at h

/-- Nonnegativity of entropic Ruzsa distance (`\label{ruzsa-calculus}` `\ref{rc-i}`):
$\mathrm{d}[p; q] \ge 0$ for finitely supported distributions `p, q`. -/
theorem ruzsaDistPMF_nonneg {p q : PMF G} (hp : IsFinSupp p) (hq : IsFinSupp q) :
    0 ≤ ruzsaDistPMF p q := by
  have hind : AreIndepRV (p.prod q) Prod.fst Prod.snd := by
    rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]
    exact PMF.map_id (p.prod q)
  have hmax := entropyRV_le_entropyRV_add_of_indep (hp.prod hq) hind
  rw [entropyRV_def, entropyRV_def, entropyRV_def, map_fst_prod_pmf, map_snd_prod_pmf,
    max_le_iff] at hmax
  rw [ruzsaDistPMF]
  linarith

/-- Nonnegativity of `ruzsaDistRV` (`\label{ruzsa-calculus}` `\ref{rc-i}`). -/
theorem ruzsaDistRV_nonneg {Ω₁ Ω₂ : Type*} {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) : 0 ≤ ruzsaDistRV P₁ X P₂ Y :=
  ruzsaDistPMF_nonneg (hP₁.map X) (hP₂.map Y)

/-- Nonnegativity of conditional Ruzsa distance $\mathrm{d}[X; Y \mid W] \ge 0$. -/
theorem condRuzsaDistRV_nonneg {Ω₁ Ω₂ γ : Type*} {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) (W : Ω₂ → γ) :
    0 ≤ condRuzsaDistRV P₁ X P₂ hP₂ Y W := by
  rw [condRuzsaDistRV]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs with hw
  · exact mul_nonneg ENNReal.toReal_nonneg
      (ruzsaDistPMF_nonneg (hP₁.map X) ((hP₂.filter _ hw).map Y))
  · exact le_rfl

/-- Entropy difference is bounded by twice the Ruzsa distance:
$\frac{1}{2}|\mathbf{H}[p] - \mathbf{H}[q]| \le \mathrm{d}[p; q]$. -/
theorem half_abs_entropyPMF_sub_le_ruzsaDistPMF {p q : PMF G}
    (hp : IsFinSupp p) (hq : IsFinSupp q) :
    (1 / 2 : ℝ) * |entropyPMF p - entropyPMF q| ≤ ruzsaDistPMF p q := by
  have hind : AreIndepRV (p.prod q) Prod.fst Prod.snd := by
    rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]
    exact PMF.map_id (p.prod q)
  have hmax := entropyRV_le_entropyRV_add_of_indep (hp.prod hq) hind
  rw [entropyRV_def, entropyRV_def, entropyRV_def, map_fst_prod_pmf, map_snd_prod_pmf,
    max_le_iff] at hmax
  have habs : |entropyPMF p - entropyPMF q| ≤ 2 * ruzsaDistPMF p q := by
    rw [ruzsaDistPMF, abs_le]
    constructor <;> linarith
  linarith

/-- Conditional Ruzsa submodularity (`\label{ruzsa-calculus}` `\ref{rc-v}`):
if `(X, Z)` is independent of `Y`, then
$\mathbf{H}[X - Z] \le \mathbf{H}[X - Y] + \mathbf{H}[Y - Z] - \mathbf{H}[Y]$. -/
theorem entropyRV_sub_le_of_indep_right {Ω : Type*} {P : PMF Ω} (hP : IsFinSupp P)
    {X Y Z : Ω → G} (hind : AreIndepRV P (fun ω ↦ (X ω, Z ω)) Y) :
    entropyRV P (fun ω ↦ X ω - Z ω) ≤
      entropyRV P (fun ω ↦ X ω - Y ω) + entropyRV P (fun ω ↦ Y ω - Z ω) - entropyRV P Y := by
  have hcmi := condMutualInfoRV_nonneg_of_isFinSupp hP
    (fun ω ↦ X ω - Y ω) Z (fun ω ↦ X ω - Z ω)
  rw [condMutualInfoRV_eq_joint] at hcmi
  have h1 : entropyRV P (fun ω ↦ (X ω - Y ω, X ω - Z ω)) ≤
      entropyRV P (fun ω ↦ X ω - Y ω) + entropyRV P (fun ω ↦ Y ω - Z ω) := by
    have hbij : (fun ω ↦ (X ω - Y ω, X ω - Z ω)) =
        (fun p : G × G ↦ (p.1, p.1 + p.2)) ∘ (fun ω ↦ (X ω - Y ω, Y ω - Z ω)) := by
      ext ω <;> simp [sub_add_sub_cancel]
    rw [hbij, entropyRV_comp_of_injOn P hP fun a _ b _ hab ↦
      Prod.ext (Prod.mk.inj hab).1 (add_left_cancel ((Prod.mk.inj hab).2.trans
        (congrArg (· + b.2) (Prod.mk.inj hab).1.symm)))]
    have hmi := mutualInfoRV_nonneg_of_isFinSupp hP (fun ω ↦ X ω - Y ω) (fun ω ↦ Y ω - Z ω)
    rw [mutualInfoRV_def] at hmi
    linarith
  have h2 : entropyRV P (fun ω ↦ (Z ω, X ω - Z ω)) = entropyRV P (fun ω ↦ (X ω, Z ω)) := by
    have hbij : (fun ω ↦ (Z ω, X ω - Z ω)) =
        (fun p : G × G ↦ (p.2, p.1 - p.2)) ∘ (fun ω ↦ (X ω, Z ω)) := rfl
    rw [hbij]
    exact entropyRV_comp_of_injOn P hP fun a _ b _ hab ↦
      Prod.ext (sub_left_inj.mp ((Prod.mk.inj hab).2.trans
        (congrArg (b.1 - ·) (Prod.mk.inj hab).1.symm))) (Prod.mk.inj hab).1
  have h3 : entropyRV P (fun ω ↦ ((X ω - Y ω, Z ω), X ω - Z ω)) =
      entropyRV P (fun ω ↦ ((X ω, Z ω), Y ω)) := by
    have hbij : (fun ω ↦ ((X ω - Y ω, Z ω), X ω - Z ω)) =
        (fun p : (G × G) × G ↦ ((p.1.1 - p.2, p.1.2), p.1.1 - p.1.2)) ∘
          (fun ω ↦ ((X ω, Z ω), Y ω)) := rfl
    rw [hbij]
    refine entropyRV_comp_of_injOn P hP fun a _ b _ hab ↦ ?_
    have hz : a.1.2 = b.1.2 := (Prod.mk.inj (Prod.mk.inj hab).1).2
    have hx : a.1.1 = b.1.1 := sub_left_inj.mp ((Prod.mk.inj hab).2.trans
      (congrArg (b.1.1 - ·) hz.symm))
    have hy : a.2 = b.2 := sub_right_inj.mp ((Prod.mk.inj (Prod.mk.inj hab).1).1.trans
      (congrArg (· - b.2) hx.symm))
    exact Prod.ext (Prod.ext hx hz) hy
  rw [h2, h3, hind.entropyRV_prod hP] at hcmi
  linarith

/-- Two-variable Kaimanovich--Vershik--Madiman inequality (`\eqref{kv-1}`, $n = 2$):
for jointly independent `X, Y₁, Y₂`,
$\mathbf{H}[X + Y_1 + Y_2] + \mathbf{H}[X] \le \mathbf{H}[X + Y_1] + \mathbf{H}[X + Y_2]$. -/
theorem entropyRV_add_add_sub_le {Ω : Type*} {P : PMF Ω} (hP : IsFinSupp P)
    {X Y₁ Y₂ : Ω → G} (hX_Y12 : AreIndepRV P X (fun ω ↦ (Y₁ ω, Y₂ ω)))
    (hY1_Y2 : AreIndepRV P Y₁ Y₂) :
    entropyRV P (fun ω ↦ X ω + Y₁ ω + Y₂ ω) + entropyRV P X ≤
      entropyRV P (fun ω ↦ X ω + Y₁ ω) + entropyRV P (fun ω ↦ X ω + Y₂ ω) := by
  have hcmi := condMutualInfoRV_nonneg_of_isFinSupp hP
    (fun ω ↦ X ω + Y₁ ω) (fun ω ↦ X ω + Y₂ ω) (fun ω ↦ X ω + Y₁ ω + Y₂ ω)
  rw [condMutualInfoRV_eq_joint] at hcmi
  have hY2_ind : AreIndepRV P Y₂ (fun ω ↦ X ω + Y₁ ω) := by
    have h1 := indep_pair_of_indep_right hX_Y12 hY1_Y2
    rw [show (fun ω ↦ X ω + Y₁ ω) = (fun p : G × G ↦ p.1 + p.2) ∘ (fun ω ↦ (X ω, Y₁ ω)) from rfl]
    exact h1.comp id _
  have hY1_ind : AreIndepRV P Y₁ (fun ω ↦ X ω + Y₂ ω) := by
    have h1 := indep_pair_of_indep_left hX_Y12 hY1_Y2
    rw [show (fun ω ↦ X ω + Y₂ ω) = (fun p : G × G ↦ p.1 + p.2) ∘ (fun ω ↦ (X ω, Y₂ ω)) from rfl]
    exact h1.comp id _
  have h1 : entropyRV P (fun ω ↦ (X ω + Y₁ ω, X ω + Y₁ ω + Y₂ ω)) =
      entropyRV P (fun ω ↦ X ω + Y₁ ω) + entropyRV P Y₂ := by
    have hbij : (fun ω ↦ (X ω + Y₁ ω, X ω + Y₁ ω + Y₂ ω)) =
        (fun p : G × G ↦ (p.2, p.2 + p.1)) ∘ (fun ω ↦ (Y₂ ω, X ω + Y₁ ω)) := rfl
    rw [hbij, entropyRV_comp_of_injOn P hP (fun a _ b _ hab ↦
      Prod.ext (add_right_inj a.2 |>.mp ((Prod.mk.inj hab).2.trans
        (congrArg (· + b.1) (Prod.mk.inj hab).1.symm))) (Prod.mk.inj hab).1),
      hY2_ind.entropyRV_prod hP, add_comm]
  have h2 : entropyRV P (fun ω ↦ (X ω + Y₂ ω, X ω + Y₁ ω + Y₂ ω)) =
      entropyRV P (fun ω ↦ X ω + Y₂ ω) + entropyRV P Y₁ := by
    have hbij : (fun ω ↦ (X ω + Y₂ ω, X ω + Y₁ ω + Y₂ ω)) =
        (fun p : G × G ↦ (p.2, p.2 + p.1)) ∘ (fun ω ↦ (Y₁ ω, X ω + Y₂ ω)) := by
      ext ω <;> simp [add_comm, add_left_comm]
    rw [hbij, entropyRV_comp_of_injOn P hP (fun a _ b _ hab ↦
      Prod.ext (add_right_inj a.2 |>.mp ((Prod.mk.inj hab).2.trans
        (congrArg (· + b.1) (Prod.mk.inj hab).1.symm))) (Prod.mk.inj hab).1),
      hY1_ind.entropyRV_prod hP, add_comm]
  have h3 : entropyRV P (fun ω ↦ ((X ω + Y₁ ω, X ω + Y₂ ω), X ω + Y₁ ω + Y₂ ω)) =
      entropyRV P X + (entropyRV P Y₁ + entropyRV P Y₂) := by
    have hbij : (fun ω ↦ ((X ω + Y₁ ω, X ω + Y₂ ω), X ω + Y₁ ω + Y₂ ω)) =
        (fun p : G × (G × G) ↦ ((p.1 + p.2.1, p.1 + p.2.2), p.1 + p.2.1 + p.2.2)) ∘
          (fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))) := rfl
    rw [hbij]
    have hinj : Function.Injective
        (fun p : G × (G × G) ↦ ((p.1 + p.2.1, p.1 + p.2.2), p.1 + p.2.1 + p.2.2)) := by
      intro a b hab
      have h_1 : a.1 + a.2.1 = b.1 + b.2.1 := (Prod.mk.inj (Prod.mk.inj hab).1).1
      have h_2 : a.1 + a.2.2 = b.1 + b.2.2 := (Prod.mk.inj (Prod.mk.inj hab).1).2
      have h_3 : a.1 + a.2.1 + a.2.2 = b.1 + b.2.1 + b.2.2 := (Prod.mk.inj hab).2
      have hy2 : a.2.2 = b.2.2 := add_right_inj (a.1 + a.2.1) |>.mp
        (h_3.trans (congrArg (· + b.2.2) h_1.symm))
      have hx : a.1 = b.1 := add_left_inj a.2.2 |>.mp
        (h_2.trans (congrArg (b.1 + ·) hy2.symm))
      have hy1 : a.2.1 = b.2.1 := add_right_inj a.1 |>.mp
        (h_1.trans (congrArg (· + b.2.1) hx.symm))
      exact Prod.ext hx (Prod.ext hy1 hy2)
    rw [entropyRV_comp_of_injOn P hP hinj.injOn, hX_Y12.entropyRV_prod hP,
      hY1_Y2.entropyRV_prod hP]
  rw [h1, h2, h3] at hcmi
  linarith

omit [AddCommGroup G] in
private lemma ruzsaDist_triple_exists {p q r : PMF G}
    (hp : IsFinSupp p) (hq : IsFinSupp q) (hr : IsFinSupp r) :
    ∃ (P : PMF (Fin 3 → G)) (_ : IsFinSupp P) (X Y Z : (Fin 3 → G) → G),
      P.map X = p ∧ P.map Y = q ∧ P.map Z = r ∧
      AreIndepRV P (fun ω ↦ (X ω, Y ω)) Z ∧
      AreIndepRV P (fun ω ↦ (X ω, Z ω)) Y ∧
      AreIndepRV P X (fun ω ↦ (Y ω, Z ω)) ∧
      AreIndepRV P X Y ∧ AreIndepRV P Y Z ∧ AreIndepRV P X Z := by
  let ps : Fin 3 → PMF G := ![p, q, r]
  have hps : ∀ i : Fin 3, IsFinSupp (ps i) := by
    intro i; fin_cases i <;> assumption
  refine ⟨prodFinsetPMF hps, isFinSupp_prodFinsetPMF hps,
    fun f ↦ f 0, fun f ↦ f 1, fun f ↦ f 2,
    prodFinsetPMF_map_eval hps 0, prodFinsetPMF_map_eval hps 1, prodFinsetPMF_map_eval hps 2,
    prodFinsetPMF_indep_pair_eval hps (i := 0) (j := 1) (k := 2) (by decide) (by decide),
    prodFinsetPMF_indep_pair_eval hps (i := 0) (j := 2) (k := 1) (by decide) (by decide),
    prodFinsetPMF_indep_eval_pair hps (i := 0) (j := 1) (k := 2) (by decide) (by decide),
    prodFinsetPMF_indep_eval hps (i := 0) (j := 1) (by decide),
    prodFinsetPMF_indep_eval hps (i := 1) (j := 2) (by decide),
    prodFinsetPMF_indep_eval hps (i := 0) (j := 2) (by decide)⟩

/-- Self-distance bound: $\mathrm{d}[q; q] \le 2\,\mathrm{d}[p; q]$ for finitely supported
distributions `p, q`. -/
theorem ruzsaDistPMF_self_le_two_mul {p q : PMF G} (hp : IsFinSupp p) (hq : IsFinSupp q) :
    ruzsaDistPMF q q ≤ 2 * ruzsaDistPMF p q := by
  obtain ⟨P, hP, X, Y₁, Y₂, hX, hY1, hY2, hXY1_Y2, hXY2_Y1, hX_Y12, hXY1, hY12, hXY2⟩ :=
    ruzsaDist_triple_exists hp hq hq
  let U : (Fin 3 → G) → G := fun ω ↦ X ω + Y₁ ω
  let V : (Fin 3 → G) → G := fun ω ↦ X ω + Y₂ ω
  let W : (Fin 3 → G) → G := fun ω ↦ X ω + Y₁ ω + Y₂ ω
  have hcmi := condMutualInfoRV_nonneg_of_isFinSupp hP U V W
  rw [condMutualInfoRV_eq_joint] at hcmi
  have h1 : entropyRV P (fun ω ↦ (U ω, W ω)) =
      entropyRV P (fun ω ↦ X ω + Y₁ ω) + entropyRV P Y₂ := by
    have hbij : (fun ω ↦ (U ω, W ω)) =
        (fun a : G × G ↦ (a.1, a.1 + a.2)) ∘ (fun ω ↦ (X ω + Y₁ ω, Y₂ ω)) := rfl
    have hinj : Function.Injective (fun a : G × G ↦ (a.1, a.1 + a.2)) := by
      intro a b h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      refine Prod.ext h1 (add_left_cancel (a := b.1) ?_)
      calc b.1 + a.2 = a.1 + a.2 := congrArg (· + a.2) h1.symm
        _ = b.1 + b.2 := h2
    have hind : AreIndepRV P (fun ω ↦ X ω + Y₁ ω) Y₂ :=
      hXY1_Y2.comp (fun a ↦ a.1 + a.2) id
    rw [hbij, entropyRV_comp_of_injOn P hP hinj.injOn, hind.entropyRV_prod hP]
  have h2 : entropyRV P (fun ω ↦ (V ω, W ω)) =
      entropyRV P (fun ω ↦ X ω + Y₂ ω) + entropyRV P Y₁ := by
    have hbij : (fun ω ↦ (V ω, W ω)) =
        (fun a : G × G ↦ (a.1, a.1 + a.2)) ∘ (fun ω ↦ (X ω + Y₂ ω, Y₁ ω)) := by
      ext ω <;> simp [V, W, add_comm, add_left_comm]
    have hinj : Function.Injective (fun a : G × G ↦ (a.1, a.1 + a.2)) := by
      intro a b h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      refine Prod.ext h1 (add_left_cancel (a := b.1) ?_)
      calc b.1 + a.2 = a.1 + a.2 := congrArg (· + a.2) h1.symm
        _ = b.1 + b.2 := h2
    have hind : AreIndepRV P (fun ω ↦ X ω + Y₂ ω) Y₁ :=
      hXY2_Y1.comp (fun a ↦ a.1 + a.2) id
    rw [hbij, entropyRV_comp_of_injOn P hP hinj.injOn, hind.entropyRV_prod hP]
  have h3 : entropyRV P (fun ω ↦ ((U ω, V ω), W ω)) =
      entropyRV P X + entropyRV P Y₁ + entropyRV P Y₂ := by
    have hbij : (fun ω ↦ ((U ω, V ω), W ω)) =
        (fun a : G × G × G ↦ ((a.1 + a.2.1, a.1 + a.2.2), a.1 + a.2.1 + a.2.2)) ∘
          (fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))) := rfl
    have hinj : Function.Injective
        (fun a : G × G × G ↦ ((a.1 + a.2.1, a.1 + a.2.2), a.1 + a.2.1 + a.2.2)) := by
      intro a b h
      have h1 := (Prod.mk.inj (Prod.mk.inj h).1).1
      have h2 := (Prod.mk.inj (Prod.mk.inj h).1).2
      have h3 := (Prod.mk.inj h).2
      have hy2 : a.2.2 = b.2.2 := add_left_cancel (a := b.1 + b.2.1) (by
        calc (b.1 + b.2.1) + a.2.2 = (a.1 + a.2.1) + a.2.2 := congrArg (· + a.2.2) h1.symm
          _ = (b.1 + b.2.1) + b.2.2 := h3)
      have hy1 : a.2.1 = b.2.1 := add_left_cancel (a := b.1 + b.2.2) (by
        calc (b.1 + b.2.2) + a.2.1 = (a.1 + a.2.2) + a.2.1 := congrArg (· + a.2.1) h2.symm
          _ = a.1 + a.2.1 + a.2.2 := by abel
          _ = b.1 + b.2.1 + b.2.2 := h3
          _ = (b.1 + b.2.2) + b.2.1 := by abel)
      have hx : a.1 = b.1 := add_right_cancel (b := b.2.1) (by
        calc a.1 + b.2.1 = a.1 + a.2.1 := congrArg (a.1 + ·) hy1.symm
          _ = b.1 + b.2.1 := h1)
      exact Prod.ext hx (Prod.ext hy1 hy2)
    rw [hbij, entropyRV_comp_of_injOn P hP hinj.injOn, hX_Y12.entropyRV_prod hP,
      hY12.entropyRV_prod hP, add_assoc]
  have hW_ge : entropyRV P (fun ω ↦ Y₁ ω + Y₂ ω) ≤ entropyRV P W := by
    have hind : AreIndepRV P (fun ω ↦ Y₁ ω + Y₂ ω) X :=
      (hX_Y12.comp id (fun a ↦ a.1 + a.2)).symm
    have hle := entropyRV_le_entropyRV_add_of_indep hP hind
    have hW_eq : (fun ω ↦ (Y₁ ω + Y₂ ω) + X ω) = W := funext fun ω ↦ by dsimp [W]; abel
    rw [hW_eq] at hle
    exact le_trans (le_max_left _ _) hle
  have hY12' : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = q.prod q := by
    rw [show P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = (P.map Y₁).prod (P.map Y₂) from hY12, hY1, hY2]
  have hXY1' : P.map (fun ω ↦ (X ω, Y₁ ω)) = p.prod q := by
    rw [show P.map (fun ω ↦ (X ω, Y₁ ω)) = (P.map X).prod (P.map Y₁) from hXY1, hX, hY1]
  have hXY2' : P.map (fun ω ↦ (X ω, Y₂ ω)) = p.prod q := by
    rw [show P.map (fun ω ↦ (X ω, Y₂ ω)) = (P.map X).prod (P.map Y₂) from hXY2, hX, hY2]
  have heY12 : entropyPMF ((q.prod q).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ Y₁ ω + Y₂ ω) := by
    rw [← hY12', PMF.map_comp, entropyRV_def]; rfl
  have heXY1 : entropyPMF ((p.prod q).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ X ω + Y₁ ω) := by
    rw [← hXY1', PMF.map_comp, entropyRV_def]; rfl
  have heXY2 : entropyPMF ((p.prod q).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ X ω + Y₂ ω) := by
    rw [← hXY2', PMF.map_comp, entropyRV_def]; rfl
  rw [ruzsaDistPMF, ruzsaDistPMF, heY12, heXY1, ← hX, ← hY1]
  have he12' : entropyRV P (fun ω ↦ X ω + Y₁ ω) = entropyRV P (fun ω ↦ X ω + Y₂ ω) := by
    rw [← heXY1, heXY2]
  change entropyRV P (fun ω ↦ Y₁ ω + Y₂ ω) - 1 / 2 * entropyRV P Y₁ - 1 / 2 * entropyRV P Y₁ ≤
    2 * (entropyRV P (fun ω ↦ X ω + Y₁ ω) - 1 / 2 * entropyRV P X - 1 / 2 * entropyRV P Y₁)
  linarith

/-- Signed entropic Ruzsa triangle inequality (`\label{ruzsa-calculus}` `\ref{rc-i}`):
$\mathrm{d}[p; -r] \le \mathrm{d}[p; q] + \mathrm{d}[q; r]$. -/
theorem ruzsaDistPMF_neg_right_triangle {p q r : PMF G}
    (hp : IsFinSupp p) (hq : IsFinSupp q) (hr : IsFinSupp r) :
    ruzsaDistPMF p (r.map Neg.neg) ≤ ruzsaDistPMF p q + ruzsaDistPMF q r := by
  obtain ⟨P, hP, X, Y, Z, hX, hY, hZ, _, hXZ_Y, _, hXY, hYZ, hXZ⟩ :=
    ruzsaDist_triple_exists hp hq hr
  have hXZ_Y' : AreIndepRV P (fun ω ↦ (X ω, Z ω)) (fun ω ↦ -Y ω) :=
    hXZ_Y.comp id Neg.neg
  have hsub := entropyRV_sub_le_of_indep_right hP hXZ_Y'
  have hXZ_neg : P.map (fun ω ↦ (X ω, -Z ω)) = p.prod (r.map Neg.neg) := by
    classical
    refine PMF.ext fun ⟨a, b⟩ ↦ ?_
    have h1 := DFunLike.congr_fun hXZ (a, -b)
    simp only [PMF.map_apply, PMF.prod_apply] at h1 ⊢
    rw [tsum_eq_single (-b) (fun y hy ↦ by
      have hne : b ≠ -y := fun h ↦ hy (by rw [h, neg_neg])
      simp [hne])]
    simp only [neg_neg, ↓reduceIte]
    rw [← hX, ← hZ, PMF.map_apply, PMF.map_apply, ← h1]
    refine tsum_congr fun ω ↦ ?_
    simp only [Prod.mk.injEq]
    by_cases ha : a = X ω <;> by_cases hb : b = -Z ω
    · simp [ha, hb]
    · have hb' : -b ≠ Z ω := fun h' ↦ hb (by simp [← h'])
      simp [ha, hb, hb']
    · simp [ha]
    · simp [ha]
  have hXY' : P.map (fun ω ↦ (X ω, Y ω)) = p.prod q := by
    rw [show P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) from hXY, hX, hY]
  have hYZ' : P.map (fun ω ↦ (Y ω, Z ω)) = q.prod r := by
    rw [show P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) from hYZ, hY, hZ]
  have heXZ : entropyPMF ((p.prod (r.map Neg.neg)).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ X ω - Z ω) := by
    rw [← hXZ_neg, PMF.map_comp, entropyRV_def]
    congr 1; ext ω; simp [sub_eq_add_neg]
  have heXY : entropyPMF ((p.prod q).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ X ω + Y ω) := by
    rw [← hXY', PMF.map_comp, entropyRV_def]; rfl
  have heYZ : entropyPMF ((q.prod r).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ Y ω + Z ω) := by
    rw [← hYZ', PMF.map_comp, entropyRV_def]; rfl
  have hs2 : (fun ω ↦ X ω - -Y ω) = (fun ω ↦ X ω + Y ω) := by ext ω; simp
  have hs3 : entropyRV P (fun ω ↦ -Y ω - Z ω) = entropyRV P (fun ω ↦ Y ω + Z ω) := by
    rw [← entropyRV_neg P (fun ω ↦ -Y ω - Z ω)]
    congr 1; ext ω; abel
  rw [hs2, hs3, entropyRV_neg] at hsub
  rw [ruzsaDistPMF, ruzsaDistPMF, ruzsaDistPMF, heXZ, heXY, heYZ, entropyPMF_map_neg,
    ← hX, ← hY, ← hZ]
  change entropyRV P (fun ω ↦ X ω - Z ω) - 1 / 2 * entropyRV P X - 1 / 2 * entropyRV P Z ≤
    entropyRV P (fun ω ↦ X ω + Y ω) - 1 / 2 * entropyRV P X - 1 / 2 * entropyRV P Y +
      (entropyRV P (fun ω ↦ Y ω + Z ω) - 1 / 2 * entropyRV P Y - 1 / 2 * entropyRV P Z)
  linarith

/-- Signed entropic Ruzsa triangle inequality with negated middle variable:
$\mathrm{d}[p; r] \le \mathrm{d}[p; -q] + \mathrm{d}[q; r]$. -/
theorem ruzsaDistPMF_triangle_neg_mid {p q r : PMF G}
    (hp : IsFinSupp p) (hq : IsFinSupp q) (hr : IsFinSupp r) :
    ruzsaDistPMF p r ≤ ruzsaDistPMF p (q.map Neg.neg) + ruzsaDistPMF q r := by
  have h := ruzsaDistPMF_neg_right_triangle hp (hq.map Neg.neg) (hr.map Neg.neg)
  have hrr : (r.map Neg.neg).map Neg.neg = r := by
    rw [PMF.map_comp]
    convert PMF.map_id r using 2
    ext x; simp
  rw [hrr, ruzsaDistPMF_neg_both] at h
  exact h

/-- $\mathrm{d}[p; -p] \le 2\,\mathrm{d}[p; q]$ for finitely supported distributions `p, q`. -/
theorem ruzsaDistPMF_neg_self_le_two_mul {p q : PMF G} (hp : IsFinSupp p) (hq : IsFinSupp q) :
    ruzsaDistPMF p (p.map Neg.neg) ≤ 2 * ruzsaDistPMF p q := by
  have h := ruzsaDistPMF_neg_right_triangle hp hq hp
  rw [ruzsaDistPMF_comm q p] at h
  linarith

/-- Ruzsa negation bound (`\label{ruzsa-calculus}` `\ref{rc-vii}`):
$\mathrm{d}[p; -q] \le 3\,\mathrm{d}[p; q]$. -/
theorem ruzsaDistPMF_neg_right_le_three_mul {p q : PMF G} (hp : IsFinSupp p) (hq : IsFinSupp q) :
    ruzsaDistPMF p (q.map Neg.neg) ≤ 3 * ruzsaDistPMF p q := by
  have h1 := ruzsaDistPMF_neg_right_triangle hp hq hq
  have h2 := ruzsaDistPMF_self_le_two_mul hp hq
  linarith

/-- Entropic Ruzsa triangle inequality (`\label{ruzsa-calculus}` `\ref{rc-i}`):
$\mathrm{d}[p; r] \le \mathrm{d}[p; q] + \mathrm{d}[q; r]$. -/
theorem ruzsaDistPMF_triangle {p q r : PMF G}
    (hp : IsFinSupp p) (hq : IsFinSupp q) (hr : IsFinSupp r) :
    ruzsaDistPMF p r ≤ ruzsaDistPMF p q + ruzsaDistPMF q r := by
  obtain ⟨P, hP, X, Y, Z, hX, hY, hZ, _, hXZ_Y, _, hXY, hYZ, hXZ⟩ :=
    ruzsaDist_triple_exists hp hq hr
  have hkv := entropyRV_add_add_sub_le hP hXZ_Y.symm hXZ
  have hXZ_le : entropyRV P (fun ω ↦ X ω + Z ω) ≤ entropyRV P (fun ω ↦ Y ω + X ω + Z ω) := by
    have hind : AreIndepRV P (fun ω ↦ X ω + Z ω) Y := hXZ_Y.comp (fun a ↦ a.1 + a.2) id
    have hle := (le_max_left _ _).trans (entropyRV_le_entropyRV_add_of_indep hP hind)
    have heq : (fun ω ↦ (X ω + Z ω) + Y ω) = (fun ω ↦ Y ω + X ω + Z ω) := by
      funext ω; abel
    rwa [heq] at hle
  have hYX_comm : entropyRV P (fun ω ↦ Y ω + X ω) = entropyRV P (fun ω ↦ X ω + Y ω) := by
    congr 1; funext ω; exact add_comm _ _
  have heXZ : entropyPMF ((p.prod r).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ X ω + Z ω) := by
    have hXZ' : P.map (fun ω ↦ (X ω, Z ω)) = p.prod r := by
      rw [show P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) from hXZ, hX, hZ]
    rw [← hXZ', PMF.map_comp, entropyRV_def]; rfl
  have heXY : entropyPMF ((p.prod q).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ X ω + Y ω) := by
    have hXY' : P.map (fun ω ↦ (X ω, Y ω)) = p.prod q := by
      rw [show P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) from hXY, hX, hY]
    rw [← hXY', PMF.map_comp, entropyRV_def]; rfl
  have heYZ : entropyPMF ((q.prod r).map fun x ↦ x.1 + x.2) =
      entropyRV P (fun ω ↦ Y ω + Z ω) := by
    have hYZ' : P.map (fun ω ↦ (Y ω, Z ω)) = q.prod r := by
      rw [show P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) from hYZ, hY, hZ]
    rw [← hYZ', PMF.map_comp, entropyRV_def]; rfl
  rw [ruzsaDistPMF, ruzsaDistPMF, ruzsaDistPMF, heXZ, heXY, heYZ, ← hX, ← hY, ← hZ]
  rw [hYX_comm] at hkv
  change entropyRV P (fun ω ↦ X ω + Z ω) - 1 / 2 * entropyRV P X - 1 / 2 * entropyRV P Z ≤
    entropyRV P (fun ω ↦ X ω + Y ω) - 1 / 2 * entropyRV P X - 1 / 2 * entropyRV P Y +
      (entropyRV P (fun ω ↦ Y ω + Z ω) - 1 / 2 * entropyRV P Y - 1 / 2 * entropyRV P Z)
  linarith

/-- Signed entropic Ruzsa triangle inequality for random variables:
$\mathrm{d}[X; -Z] \le \mathrm{d}[X; Y] + \mathrm{d}[Y; Z]$. -/
theorem ruzsaDistRV_neg_right_triangle {Ω₁ Ω₂ Ω₃ : Type*}
    {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G)
    {P₃ : PMF Ω₃} (hP₃ : IsFinSupp P₃) (Z : Ω₃ → G) :
    ruzsaDistRV P₁ X P₃ (fun ω ↦ -Z ω) ≤ ruzsaDistRV P₁ X P₂ Y + ruzsaDistRV P₂ Y P₃ Z := by
  rw [ruzsaDistRV, ruzsaDistRV, ruzsaDistRV,
    show (fun ω ↦ -Z ω) = Neg.neg ∘ Z from rfl, ← PMF.map_comp]
  exact ruzsaDistPMF_neg_right_triangle (hP₁.map X) (hP₂.map Y) (hP₃.map Z)

/-- Signed entropic Ruzsa triangle inequality with negated middle variable:
$\mathrm{d}[X; Z] \le \mathrm{d}[X; -Y] + \mathrm{d}[Y; Z]$. -/
theorem ruzsaDistRV_triangle_neg_mid {Ω₁ Ω₂ Ω₃ : Type*}
    {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G)
    {P₃ : PMF Ω₃} (hP₃ : IsFinSupp P₃) (Z : Ω₃ → G) :
    ruzsaDistRV P₁ X P₃ Z ≤ ruzsaDistRV P₁ X P₂ (fun ω ↦ -Y ω) + ruzsaDistRV P₂ Y P₃ Z := by
  rw [ruzsaDistRV, ruzsaDistRV, ruzsaDistRV,
    show (fun ω ↦ -Y ω) = Neg.neg ∘ Y from rfl, ← PMF.map_comp]
  exact ruzsaDistPMF_triangle_neg_mid (hP₁.map X) (hP₂.map Y) (hP₃.map Z)

/-- Entropic Ruzsa triangle inequality for random variables (`\label{ruzsa-calculus}` `\ref{rc-i}`):
$\mathrm{d}[X; Z] \le \mathrm{d}[X; Y] + \mathrm{d}[Y; Z]$. -/
theorem ruzsaDistRV_triangle {Ω₁ Ω₂ Ω₃ : Type*}
    {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G)
    {P₃ : PMF Ω₃} (hP₃ : IsFinSupp P₃) (Z : Ω₃ → G) :
    ruzsaDistRV P₁ X P₃ Z ≤ ruzsaDistRV P₁ X P₂ Y + ruzsaDistRV P₂ Y P₃ Z :=
  ruzsaDistPMF_triangle (hP₁.map X) (hP₂.map Y) (hP₃.map Z)

/-- Ruzsa negation bound for random variables (`\label{ruzsa-calculus}` `\ref{rc-vii}`):
$\mathrm{d}[X; -Y] \le 3\,\mathrm{d}[X; Y]$. -/
theorem ruzsaDistRV_neg_right_le_three_mul {Ω₁ Ω₂ : Type*}
    {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) :
    ruzsaDistRV P₁ X P₂ (fun ω ↦ -Y ω) ≤ 3 * ruzsaDistRV P₁ X P₂ Y := by
  rw [ruzsaDistRV, ruzsaDistRV, show (fun ω ↦ -Y ω) = Neg.neg ∘ Y from rfl, ← PMF.map_comp]
  exact ruzsaDistPMF_neg_right_le_three_mul (hP₁.map X) (hP₂.map Y)

/-- Conditioning bound (`\label{ruzsa-calculus}` `\ref{rc-viii}`):
$\mathrm{d}[X; Y \mid Z] \le \mathrm{d}[X; Y] + \frac{1}{2}\mathbf{I}[Y : Z]$. -/
theorem condRuzsaDistRV_le_add_half_mutualInfoRV {Ω₁ Ω₂ γ : Type*}
    {P₁ : PMF Ω₁} (hP₁ : IsFinSupp P₁) (X : Ω₁ → G)
    {P₂ : PMF Ω₂} (hP₂ : IsFinSupp P₂) (Y : Ω₂ → G) (Z : Ω₂ → γ) :
    condRuzsaDistRV P₁ X P₂ hP₂ Y Z ≤
      ruzsaDistRV P₁ X P₂ Y + (1 / 2 : ℝ) * mutualInfoRV P₂ Y Z := by
  classical
  let pX : PMF G := P₁.map X
  have hpX : IsFinSupp pX := hP₁.map X
  let Q : PMF (G × Ω₂) := pX.prod P₂
  have hQ : IsFinSupp Q := hpX.prod hP₂
  let X' : G × Ω₂ → G := Prod.fst
  let Y' : G × Ω₂ → G := fun ω ↦ Y ω.2
  let Z' : G × Ω₂ → γ := fun ω ↦ Z ω.2
  have hmapZ' : Q.map Z' = P₂.map Z := by
    rw [show Z' = Z ∘ Prod.snd from rfl, ← PMF.map_comp, map_snd_prod_pmf]
  have hmapXY' : (Q.map fun ω ↦ (X' ω, Y' ω)) = pX.prod (P₂.map Y) := by
    refine PMF.ext fun ⟨x, y⟩ ↦ ?_
    simp only [Q, X', Y', PMF.map_apply, PMF.prod_apply]
    rw [tsum_prod', tsum_eq_single x (fun a ha ↦ by simp [ne_comm.mp ha])]
    simp [← ENNReal.tsum_mul_left]
  have huncond : entropyRV Q (fun ω ↦ X' ω + Y' ω) =
      ruzsaDistRV P₁ X P₂ Y + (1 / 2 : ℝ) * entropyPMF pX + (1 / 2 : ℝ) * entropyRV P₂ Y := by
    rw [entropyRV_def, show (fun ω : G × Ω₂ ↦ X' ω + Y' ω) =
        (fun p : G × G ↦ p.1 + p.2) ∘ (fun ω ↦ (X' ω, Y' ω)) from rfl,
      ← PMF.map_comp, hmapXY', ruzsaDistRV, ruzsaDistPMF, entropyRV_def]
    dsimp only [pX]
    ring
  have hfibQ := condEntropyRV_eq_sum_fiber_of_isFinSupp hQ (fun ω ↦ X' ω + Y' ω) Z'
  have hfibP := condEntropyRV_eq_sum_fiber_of_isFinSupp hP₂ Y Z
  have hfinZ : (hQ.map Z').toFinset = (hP₂.map Z).toFinset := by
    ext z; simp [hmapZ']
  have hsum_fib : condEntropyRV Q (fun ω ↦ X' ω + Y' ω) Z' =
      condRuzsaDistRV P₁ X P₂ hP₂ Y Z + (1 / 2 : ℝ) * entropyPMF pX +
        (1 / 2 : ℝ) * condEntropyRV P₂ Y Z := by
    rw [hfibQ, hfinZ, hfibP, condRuzsaDistRV, Finset.mul_sum]
    have hsum1 : ∑ z ∈ (hP₂.map Z).toFinset, ((P₂.map Z) z).toReal = 1 := by
      have h1 : ∑' z : γ, ((P₂.map Z) z).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq fun z ↦ (P₂.map Z).apply_ne_top z, (P₂.map Z).tsum_coe,
          ENNReal.toReal_one]
      rw [← h1, tsum_eq_sum (s := (hP₂.map Z).toFinset) (L := .unconditional _) (fun z hz ↦ by
        have hz0 : (P₂.map Z) z = 0 :=
          ((P₂.map Z).apply_eq_zero_iff z).mpr fun hm ↦ hz ((hP₂.map Z).mem_toFinset.mpr hm)
        simp [hz0])]
    have hmid : (1 / 2 : ℝ) * entropyPMF pX =
        ∑ z ∈ (hP₂.map Z).toFinset,
          ((P₂.map Z) z).toReal * ((1 / 2 : ℝ) * entropyPMF pX) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    rw [hmid, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz0 : (P₂.map Z) z ≠ 0 :=
      ((P₂.map Z).mem_support_iff z).mp ((hP₂.map Z).mem_toFinset.mp hz)
    obtain ⟨ω₂, hω₂, hZω₂⟩ := (PMF.mem_support_map_iff Z P₂ z).1
      (((P₂.map Z).mem_support_iff z).2 hz0)
    obtain ⟨x₀, hx₀⟩ := pX.support_nonempty
    have hneQ : ∃ ω ∈ Z' ⁻¹' {z}, ω ∈ Q.support :=
      ⟨(x₀, ω₂), hZω₂, (mem_support_prod_pmf pX P₂ (x₀, ω₂)).2 ⟨hx₀, hω₂⟩⟩
    have hneP : ∃ ω ∈ Z ⁻¹' {z}, ω ∈ P₂.support := ⟨ω₂, hZω₂, hω₂⟩
    simp only [hneQ, hneP, ↓reduceDIte, hmapZ']
    have hfilt_prod : Q.filter (Z' ⁻¹' {z}) hneQ = pX.prod (P₂.filter (Z ⁻¹' {z}) hneP) := by
      refine PMF.ext fun ⟨x, ω⟩ ↦ ?_
      simp only [Q, Z', PMF.filter_apply, PMF.prod_apply]
      have hsum_ind : (∑' a : G × Ω₂, Set.indicator ((fun u : G × Ω₂ ↦ Z u.2) ⁻¹' {z})
          (⇑(pX.prod P₂)) a) = ∑' b : Ω₂, Set.indicator (Z ⁻¹' {z}) (⇑P₂) b := by
        rw [tsum_prod']
        have hinner : ∀ x' : G, (∑' b : Ω₂,
            Set.indicator ((fun u : G × Ω₂ ↦ Z u.2) ⁻¹' {z}) (⇑(pX.prod P₂)) (x', b)) =
            pX x' * ∑' b : Ω₂, Set.indicator (Z ⁻¹' {z}) (⇑P₂) b := fun x' ↦ by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b ↦ ?_
          by_cases hb : b ∈ Z ⁻¹' {z}
          · have hb' : (x', b) ∈ (fun u : G × Ω₂ ↦ Z u.2) ⁻¹' {z} := hb
            rw [Set.indicator_of_mem hb', Set.indicator_of_mem hb, PMF.prod_apply]
          · have hb' : (x', b) ∉ (fun u : G × Ω₂ ↦ Z u.2) ⁻¹' {z} := hb
            rw [Set.indicator_of_notMem hb', Set.indicator_of_notMem hb, mul_zero]
        simp_rw [hinner, ENNReal.tsum_mul_right, pX.tsum_coe, one_mul]
      rw [hsum_ind]
      by_cases hω : ω ∈ Z ⁻¹' {z}
      · have hω' : (x, ω) ∈ (fun u : G × Ω₂ ↦ Z u.2) ⁻¹' {z} := hω
        rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω, PMF.prod_apply, mul_assoc]
      · have hω' : (x, ω) ∉ (fun u : G × Ω₂ ↦ Z u.2) ⁻¹' {z} := hω
        simp [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]
    have hmap_sum : ((Q.filter (Z' ⁻¹' {z}) hneQ).map fun ω ↦ X' ω + Y' ω) =
        ((pX.prod ((P₂.filter (Z ⁻¹' {z}) hneP).map Y)).map fun u ↦ u.1 + u.2) := by
      rw [hfilt_prod]
      refine PMF.ext fun s ↦ ?_
      simp only [X', Y', PMF.map_apply, PMF.prod_apply]
      rw [tsum_prod', tsum_prod']
      dsimp only
      refine tsum_congr fun x ↦ ?_
      have hrhs_b : ∀ b : G,
          (if s = x + b then pX x * ∑' a : Ω₂,
            if b = Y a then (P₂.filter (Z ⁻¹' {z}) hneP) a else 0 else 0) =
          ∑' a : Ω₂, if s = x + b then
            pX x * (if b = Y a then (P₂.filter (Z ⁻¹' {z}) hneP) a else 0) else 0 := fun b ↦ by
        by_cases hsb : s = x + b <;> simp [hsb, ← ENNReal.tsum_mul_left]
      simp_rw [hrhs_b]
      rw [tsum_comm]
      refine tsum_congr fun ω ↦ ?_
      rw [tsum_eq_single (Y ω) (fun y hy ↦ by simp [hy])]
      simp
    rw [hmap_sum, ruzsaDistPMF]
    dsimp only [pX]
    ring
  have hle := condEntropyRV_le_entropyRV_of_isFinSupp hQ (fun ω ↦ X' ω + Y' ω) Z'
  rw [mutualInfoRV_def]
  rw [hsum_fib, huncond, condEntropyRV_def] at hle
  linarith

end AppendixA

end Papers.arxiv_2404_02244

end
