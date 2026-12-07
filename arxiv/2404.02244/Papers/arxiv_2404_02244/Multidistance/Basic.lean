module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.Defs
public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
public import Papers.arxiv_2404_02244.Entropy.RuzsaBounds

/-!
# Multidistance and Conditional Multidistance

Definitions and basic inequalities for unconditional multidistance `\label{multi-def}` and
conditional multidistance `\eqref{multi-def-cond}`, `\eqref{multi-def-cond-alt}` of finite tuples
of random variables taking values in an abelian group `G`:
- `Papers.arxiv_2404_02244.multidistPMF`, `Papers.arxiv_2404_02244.multidistRV`:
  unconditional multidistance `\label{multi-def}`.
- `Papers.arxiv_2404_02244.sum_ruzsaDist_neg_le_mul_multidist`,
  `Papers.arxiv_2404_02244.sum_ruzsaDist_self_le_two_mul_multidist`,
  `Papers.arxiv_2404_02244.multidist_const_le_mul_ruzsaDist_self`:
  relations between entropic Ruzsa distance and multidistance (`\label{lem:ruzsa-multi}` (i)–(iii)).
- `Papers.arxiv_2404_02244.ruzsaDistPMF_sum_neg_le_two_mul_multidist`,
  `Papers.arxiv_2404_02244.ruzsaDistRV_sum_neg_le_two_mul_multidist`:
  self-distance bound for sums (`\label{lem:cool-dist-fact}` (iii)).
- `Papers.arxiv_2404_02244.condMultidistRV`: conditional multidistance
  `\eqref{multi-def-cond}` and its fiber decomposition (`\eqref{multi-def-cond-alt}`).

## Source correspondence
- `main.tex`: `\label{multi-def}`,
  `\eqref{multi-def-cond}`, `\eqref{multi-def-cond-alt}`, `\label{lem:cool-dist-fact}` (iii).

## Formalization Notes
- Under the additive Ruzsa distance convention `\eqref{ruzsa-def}`, `Lemma \label{lem:ruzsa-multi}`
  (i) (`main.tex:376`) and `Lemma \label{lem:cool-dist-fact}` (iii) (`main.tex:1067`) have a sign
  mismatch in the second argument: their proofs establish $\sum_{j \ne k} \mathrm{d}[X_j; X_k] \le
  m(m-1)\,\mathrm{D}[X_I]$ and $\mathrm{d}[W; W] \le 2\,\mathrm{D}[X_I]$ respectively, whereas the
  negated forms satisfy sharp `3*` bounds (`3 m(m-1)` and `6`) and fail at `1*` (`m(m-1)` and `2`).
  See `Papers/arxiv_2404_02244/README.md` (`## Formalization Notes`) and
  `Multidistance/SignCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section Helpers

private lemma entropyRV_apply {Ω α : Type*} (P : PMF Ω) (X : Ω → α) :
    entropyRV P X = entropyPMF (P.map X) := rfl

private lemma condEntropyRV_apply {Ω α β : Type*} (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyRV P X Y = entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Y := rfl

private lemma ruzsaDistRV_apply {Ω₁ Ω₂ G : Type*} [AddCommGroup G]
    (P₁ : PMF Ω₁) (X₁ : Ω₁ → G) (P₂ : PMF Ω₂) (X₂ : Ω₂ → G) :
    ruzsaDistRV P₁ X₁ P₂ X₂ = ruzsaDistPMF (P₁.map X₁) (P₂.map X₂) := rfl

lemma prodFinsetPMF_apply {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → PMF α} (hp : ∀ i, IsFinSupp (p i)) (f : ι → α) :
    prodFinsetPMF hp f = ∏ i : ι, p i (f i) := by
  have h1 := areJointlyIndepRV_prodFinsetPMF hp f
  have hid : (fun (g : ι → α) (i : ι) ↦ g i) = id := rfl
  rw [hid, PMF.map_id] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [prodFinsetPMF_map_eval hp i]

/-- Pushing forward a product `PMF` coordinatewise yields the product of coordinate pushforwards. -/
lemma prodFinsetPMF_map_coord {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → PMF α} (hp : ∀ i, IsFinSupp (p i)) (φ : ι → α → β) :
    (prodFinsetPMF hp).map (fun f i ↦ φ i (f i)) =
      prodFinsetPMF (fun i ↦ (hp i).map (φ i)) := by
  classical
  refine PMF.ext fun g ↦ ?_
  let fib : ι → Finset α := fun i ↦ ((hp i).toFinset).filter (fun a ↦ φ i a = g i)
  let S : Finset (ι → α) := Fintype.piFinset fib
  rw [PMF.map_apply, tsum_eq_sum (s := S) (L := .unconditional _) (by
    intro f hf
    by_cases hg : g = fun i ↦ φ i (f i)
    · have hnot : f ∉ prodFinsetSupp hp := by
        intro hmem
        apply hf
        simp only [S, fib, Fintype.mem_piFinset, Finset.mem_filter]
        intro i
        exact ⟨Fintype.mem_piFinset.mp hmem i, (congrFun hg i).symm⟩
      simp only [hg, ↓reduceIte, prodFinsetPMF_apply]
      exact prodFinsetPMF_zero hp f hnot
    · simp [hg])]
  refine Eq.trans
    (Finset.sum_congr (s₁ := S) (s₂ := S) (g := fun f ↦ ∏ i : ι, p i (f i)) rfl fun f hf ↦ ?_) ?_
  · have hg : g = fun i ↦ φ i (f i) := funext fun i ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.symm
    split_ifs with h_eq
    · rw [prodFinsetPMF_apply]
    · exact absurd hg h_eq
  let e : (∀ i : ι, fib i) ≃ S :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i).1, Fintype.mem_piFinset.mpr fun i ↦ (f i).2⟩
      invFun := fun f i ↦ ⟨f.1 i, Fintype.mem_piFinset.mp f.2 i⟩
      left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [← Fintype.prod_sum (fun (i : ι) (a : fib i) ↦ p i a.1)]
  have hcoord : ∀ i : ι, (∑ a : fib i, p i a.1) = ((p i).map (φ i)) (g i) := by
    intro i
    rw [Finset.sum_coe_sort (fib i) (fun a ↦ p i a), PMF.map_apply,
      tsum_eq_sum (s := fib i) (L := .unconditional _) (fun a ha ↦ by
        simp only [fib, Finset.mem_filter, not_and] at ha
        by_cases hmem : a ∈ (hp i).toFinset
        · split_ifs with h_eq
          · exact absurd h_eq.symm (ha hmem)
          · rfl
        · have h0 : p i a = 0 :=
            ((p i).apply_eq_zero_iff a).mpr fun hm ↦ hmem ((hp i).mem_toFinset.mpr hm)
          simp [h0])]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hga : g i = φ i a := (Finset.mem_filter.mp ha).2.symm
    split_ifs
    rfl
  simp_rw [hcoord]
  rw [prodFinsetPMF_apply]

lemma prodFinsetPMF_map_equiv_subset {ι ι' α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {p : ι → PMF α} (hp : ∀ i, IsFinSupp (p i))
    {s : Finset ι} (e : ι' ≃ s) :
    (prodFinsetPMF hp).map (fun (f : ι → α) (j : ι') ↦ f (e j).1) =
      prodFinsetPMF (fun j : ι' ↦ hp (e j).1) := by
  classical
  have hres := prodFinsetPMF_map_restrict hp s
  refine PMF.ext fun g ↦ ?_
  have h1 := hres (fun u ↦ g (e.symm u))
  have hmap_eq : ((prodFinsetPMF hp).map fun (f : ι → α) (j : ι') ↦ f (e j).1) g =
      ((prodFinsetPMF hp).map fun (f : ι → α) (k : s) ↦ f k.1)
        (fun u ↦ g (e.symm u)) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun f ↦ ?_
    have hiff : g = (fun j : ι' ↦ f (e j).1) ↔
        (fun u : s ↦ g (e.symm u)) = (fun k : s ↦ f k.1) := by
      refine ⟨fun h ↦ funext fun u ↦ by simpa using congrFun h (e.symm u),
        fun h ↦ funext fun j ↦ by simpa using congrFun h (e j)⟩
    split_ifs with h1' h2' h3'
    · rfl
    · exact absurd (hiff.mp h1') h2'
    · exact absurd (hiff.mpr h3') h1'
    · rfl
  rw [hmap_eq, h1, prodFinsetPMF_apply, ← e.prod_comp (fun u : s ↦ p u.1 (g (e.symm u)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma sum_offDiag_fst {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), f p.1 =
      ((Fintype.card ι : ℝ) - 1) * ∑ i : ι, f i := by
  classical
  have h_eq : ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), f p.1 =
      ∑ x ∈ (Finset.univ : Finset ι).sigma (fun i ↦ (Finset.univ : Finset ι).erase i), f x.1 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro ⟨i, j⟩ hij
      have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_sigma.mp hij).2).1.symm
      exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩
    · intro _ _; rfl
  rw [h_eq, Finset.sum_sigma]
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | hpos
  · have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.card_univ,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos), Nat.cast_one]

private lemma sum_offDiag_snd {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), f p.2 =
      ((Fintype.card ι : ℝ) - 1) * ∑ i : ι, f i := by
  classical
  have hswap : ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), f p.2 =
      ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), f p.1 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩
    · intro _ _ _ _ h
      exact Prod.swap_injective h
    · intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
      exact ⟨p.swap, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩,
        Prod.swap_swap p⟩
    · intro _ _; rfl
  rw [hswap, sum_offDiag_fst]

end Helpers

section UnconditionalMultidist

variable {Ω G : Type*} [AddCommGroup G]

/-- Multidistance `\label{multi-def}` of a finite tuple of `G`-valued probability distributions
`p : ι → PMF G`:
$\mathrm{D}[p_I] := \mathbf{H}\!\left[\sum_{i \in I} \tilde{X}_i\right] -
\frac{1}{|I|} \sum_{i \in I} \mathbf{H}[\tilde{X}_i]$,
where $(\tilde{X}_i)_{i \in I} \sim \prod_{i \in I} p_i$ are independent (totalized to `0` if
some `p i` has infinite support). -/
noncomputable def multidistPMF {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → PMF G) : ℝ :=
  @dite ℝ (∀ i, IsFinSupp (p i)) (Classical.propDecidable _)
    (fun hp ↦ entropyPMF ((prodFinsetPMF hp).map (fun x : ι → G ↦ ∑ i, x i)) -
      (1 / (Fintype.card ι : ℝ)) * ∑ i, entropyPMF (p i))
    (fun _ ↦ 0)

/-- Definitional unfolding of `multidistPMF` when all `p i` have finite support. -/
lemma multidistPMF_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF G}
    (hp : ∀ i, IsFinSupp (p i)) :
    multidistPMF p =
      entropyPMF ((prodFinsetPMF hp).map (fun x : ι → G ↦ ∑ i, x i)) -
        (1 / (Fintype.card ι : ℝ)) * ∑ i, entropyPMF (p i) := by
  classical
  simp [multidistPMF, hp]

/-- Multidistance `\label{multi-def}` of a finite tuple of `G`-valued random variables
`X : ι → Ω → G` on `(Ω, P)`. -/
noncomputable def multidistRV {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PMF Ω) (X : ι → Ω → G) : ℝ :=
  multidistPMF (fun i ↦ P.map (X i))

/-- Unfolding lemma for `multidistRV`. -/
theorem multidistRV_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PMF Ω) (X : ι → Ω → G) :
    multidistRV P X = multidistPMF (fun i ↦ P.map (X i)) := rfl

/-- Equal marginal pushforward laws yield equal `multidistRV`. -/
lemma multidistRV_eq_of_map_eq {Ω₁ Ω₂ ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ : PMF Ω₁} {X₁ : ι → Ω₁ → G} {P₂ : PMF Ω₂} {X₂ : ι → Ω₂ → G}
    (h : ∀ i, P₁.map (X₁ i) = P₂.map (X₂ i)) :
    multidistRV P₁ X₁ = multidistRV P₂ X₂ := by
  rw [multidistRV_apply, multidistRV_apply, funext h]

/-- When `X : ι → Ω → G` are jointly independent on a finitely supported `(Ω, P)`,
`multidistRV P X` simplifies directly to
$\mathbf{H}\!\left[\sum_{i \in I} X_i\right] - \frac{1}{|I|} \sum_{i \in I} \mathbf{H}[X_i]$. -/
theorem multidistRV_eq_of_jointIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G} (hInd : AreJointlyIndepRV P X) :
    multidistRV P X =
      entropyRV P (fun ω ↦ ∑ i, X i ω) -
        (1 / (Fintype.card ι : ℝ)) * ∑ i, entropyRV P (X i) := by
  let hp : ∀ i, IsFinSupp (P.map (X i)) := fun i ↦ hP.map (X i)
  have hlaw : (P.map fun ω i ↦ X i ω) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [hInd f, prodFinsetPMF_apply]
  have hsum : ((prodFinsetPMF hp).map fun x : ι → G ↦ ∑ i, x i) =
      P.map (fun ω ↦ ∑ i, X i ω) := by
    rw [← hlaw, PMF.map_comp]
    rfl
  rw [multidistRV_apply, multidistPMF_eq hp, hsum, entropyRV_apply]
  rfl

/-- Nonnegativity of `multidistPMF` for nonempty finite tuples of finitely supported
distributions. -/
theorem multidistPMF_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ι → PMF G} (hp : ∀ i, IsFinSupp (p i)) :
    0 ≤ multidistPMF p := by
  let Q := prodFinsetPMF hp
  have hQ : IsFinSupp Q := isFinSupp_prodFinsetPMF hp
  have hterm : ∀ i₀ : ι,
      entropyPMF (p i₀) ≤ entropyPMF (Q.map fun x : ι → G ↦ ∑ i, x i) := by
    intro i₀
    have hind : AreIndepRV Q (fun f : ι → G ↦ f i₀)
        (fun f : ι → G ↦ ∑ j ∈ Finset.univ.erase i₀, f j) := by
      have hraw := prodFinsetPMF_indep_eval_finset hp (Finset.notMem_erase i₀ Finset.univ) id
        (fun v : (Finset.univ.erase i₀) → G ↦ ∑ j, v j)
      have hsum_coe : ((fun v : (Finset.univ.erase i₀) → G ↦ ∑ j, v j) ∘
          fun (f : ι → G) (j : Finset.univ.erase i₀) ↦ f j.1) =
          (fun f : ι → G ↦ ∑ j ∈ Finset.univ.erase i₀, f j) := by
        funext f
        exact Finset.sum_coe_sort (Finset.univ.erase i₀) f
      change AreIndepRV Q (fun f : ι → G ↦ f i₀)
        ((fun v : (Finset.univ.erase i₀) → G ↦ ∑ j, v j) ∘
          fun (f : ι → G) (j : Finset.univ.erase i₀) ↦ f j.1) at hraw
      rwa [hsum_coe] at hraw
    have hle := (le_max_left _ _).trans (entropyRV_le_entropyRV_add_of_indep hQ hind)
    have hsum : (fun f : ι → G ↦ f i₀ + ∑ j ∈ Finset.univ.erase i₀, f j) =
        (fun f : ι → G ↦ ∑ i, f i) := by
      funext f
      exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
    rw [hsum, entropyRV_apply, entropyRV_apply, prodFinsetPMF_map_eval hp i₀] at hle
    exact hle
  have hsum_le : ∑ i : ι, entropyPMF (p i) ≤
      (Fintype.card ι : ℝ) * entropyPMF (Q.map fun x : ι → G ↦ ∑ i, x i) := by
    calc ∑ i : ι, entropyPMF (p i)
        ≤ ∑ _i : ι, entropyPMF (Q.map fun x : ι → G ↦ ∑ i, x i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card ι : ℝ) * entropyPMF (Q.map fun x : ι → G ↦ ∑ i, x i) := by
          simp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [multidistPMF_eq hp]
  have hdiv : (1 / (Fintype.card ι : ℝ)) * ∑ i, entropyPMF (p i) ≤
      entropyPMF (Q.map fun x : ι → G ↦ ∑ i, x i) := by
    rw [one_div, inv_mul_le_iff₀ hcard]
    exact hsum_le
  linarith only [hdiv]

/-- Nonnegativity of `multidistRV` for nonempty finite tuples of finitely supported random
variables. -/
theorem multidistRV_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : PMF Ω) (X : ι → Ω → G) (hp : ∀ i, IsFinSupp (P.map (X i))) :
    0 ≤ multidistRV P X :=
  multidistPMF_nonneg hp

/-- Reindexing `multidistPMF` along an equivalence `e : ι' ≃ ι` leaves it invariant. -/
theorem multidistPMF_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (p : ι → PMF G) (e : ι' ≃ ι) :
    multidistPMF (fun j ↦ p (e j)) = multidistPMF p := by
  classical
  have hiff_supp : (∀ j, IsFinSupp (p (e j))) ↔ (∀ i, IsFinSupp (p i)) :=
    ⟨fun h i ↦ by simpa using h (e.symm i), fun h j ↦ h (e j)⟩
  by_cases hp : ∀ i, IsFinSupp (p i)
  · have hp' : ∀ j, IsFinSupp (p (e j)) := fun j ↦ hp (e j)
    let φ : (ι' → G) → (ι → G) := fun g i ↦ g (e.symm i)
    have hmap_prod : (prodFinsetPMF hp').map φ = prodFinsetPMF hp := by
      refine PMF.ext fun f ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (fun j ↦ f (e j)) (fun g hg ↦ by
        have hne : f ≠ φ g := fun heq ↦ hg (funext fun j ↦ by
          have := congrFun heq (e j)
          simpa [φ] using this.symm)
        split_ifs with h_eq
        · exact absurd h_eq hne
        · rfl)]
      have heq_f : f = φ (fun j ↦ f (e j)) := funext fun i ↦ by simp [φ]
      split_ifs with h_eq
      · rw [prodFinsetPMF_apply, prodFinsetPMF_apply]
        exact e.prod_comp (fun i ↦ p i (f i))
      · exact absurd heq_f h_eq
    have hmap_sum : ((prodFinsetPMF hp').map fun g : ι' → G ↦ ∑ j, g j) =
        ((prodFinsetPMF hp).map fun f : ι → G ↦ ∑ i, f i) := by
      rw [← hmap_prod, PMF.map_comp]
      congr 1
      funext g
      exact (e.symm.sum_comp g).symm
    have hsum_ent : ∑ j : ι', entropyPMF (p (e j)) = ∑ i : ι, entropyPMF (p i) :=
      e.sum_comp (fun i ↦ entropyPMF (p i))
    rw [multidistPMF_eq hp', multidistPMF_eq hp, hmap_sum, hsum_ent, Fintype.card_congr e]
  · have hnp' : ¬ ∀ j, IsFinSupp (p (e j)) := fun h ↦ hp (hiff_supp.mp h)
    simp [multidistPMF, hp, hnp']

/-- Reindexing `multidistRV` along an equivalence `e : ι' ≃ ι` leaves it invariant. -/
theorem multidistRV_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (P : PMF Ω) (X : ι → Ω → G) (e : ι' ≃ ι) :
    multidistRV P (fun j ↦ X (e j)) = multidistRV P X :=
  multidistPMF_reindex (fun i ↦ P.map (X i)) e

end UnconditionalMultidist

section RuzsaMultiBounds

variable {Ω G : Type*} [AddCommGroup G]

/-- First bound of `Lemma \label{lem:ruzsa-multi}` (i):
$\sum_{j \neq k} \mathrm{d}[X_j; -X_k] \le m(m-1)\,\mathrm{D}[X_I]$ (written in the additive
Ruzsa distance convention of `ruzsaDistRV` as $\sum_{j \neq k} \mathrm{d}[X_j; X_k] \le
m(m-1)\,\mathrm{D}[X_I]$). -/
theorem sum_ruzsaDist_neg_le_mul_multidist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) :
    ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), ruzsaDistRV P (X p.1) P (X p.2) ≤
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * multidistRV P X := by
  let ps : ι → PMF G := fun i ↦ P.map (X i)
  have hps : ∀ i, IsFinSupp (ps i) := fun i ↦ hP.map (X i)
  let Q := prodFinsetPMF hps
  have hQ : IsFinSupp Q := isFinSupp_prodFinsetPMF hps
  have hterm : ∀ p ∈ Finset.offDiag (Finset.univ : Finset ι),
      ruzsaDistRV P (X p.1) P (X p.2) ≤
        entropyPMF (Q.map fun f : ι → G ↦ ∑ i, f i) -
          (1 / 2 : ℝ) * entropyPMF (ps p.1) - (1 / 2 : ℝ) * entropyPMF (ps p.2) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hmap1 : Q.map (fun f : ι → G ↦ f p.1) = ps p.1 := prodFinsetPMF_map_eval hps p.1
    have hmap2 : Q.map (fun f : ι → G ↦ f p.2) = ps p.2 := prodFinsetPMF_map_eval hps p.2
    have hdist_eq : ruzsaDistRV P (X p.1) P (X p.2) =
        ruzsaDistRV Q (fun f : ι → G ↦ f p.1) Q (fun f : ι → G ↦ f p.2) :=
      ruzsaDistRV_eq_of_map_eq hmap1.symm hmap2.symm
    have hind12 : AreIndepRV Q (fun f : ι → G ↦ f p.1) (fun f : ι → G ↦ f p.2) :=
      prodFinsetPMF_indep_eval hps hne
    rw [hdist_eq, ruzsaDistRV_eq_of_indep hind12]
    have hrest : AreIndepRV Q (fun f : ι → G ↦ f p.1 + f p.2)
        (fun f : ι → G ↦ ∑ i ∈ Finset.univ \ {p.1, p.2}, f i) := by
      have hd : Disjoint ({p.1, p.2} : Finset ι) (Finset.univ \ {p.1, p.2}) :=
        Finset.disjoint_sdiff
      have h := prodFinsetPMF_indep_disjoint hps hd
      have hleft : (fun f : ι → G ↦ f p.1 + f p.2) =
          (fun g : ({p.1, p.2} : Finset ι) → G ↦
            g ⟨p.1, Finset.mem_insert_self p.1 {p.2}⟩ +
              g ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)⟩) ∘
            (fun (f : ι → G) (u : ({p.1, p.2} : Finset ι)) ↦ f u.1) := rfl
      have hright : (fun f : ι → G ↦ ∑ i ∈ Finset.univ \ {p.1, p.2}, f i) =
          (fun g : (Finset.univ \ {p.1, p.2} : Finset ι) → G ↦ ∑ u, g u) ∘
            (fun (f : ι → G) (u : (Finset.univ \ {p.1, p.2} : Finset ι)) ↦ f u.1) := by
        funext f
        exact (Finset.sum_coe_sort (Finset.univ \ {p.1, p.2}) f).symm
      rw [hleft, hright]
      exact h.comp _ _
    have hle := (le_max_left _ _).trans (entropyRV_le_entropyRV_add_of_indep hQ hrest)
    have hsum_all : (fun f : ι → G ↦ (f p.1 + f p.2) + ∑ i ∈ Finset.univ \ {p.1, p.2}, f i) =
        (fun f : ι → G ↦ ∑ i, f i) := by
      funext f
      have hsub : ({p.1, p.2} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne, add_comm]
    rw [hsum_all] at hle
    have he1 : entropyRV Q (fun f : ι → G ↦ f p.1) = entropyPMF (ps p.1) := by
      rw [entropyRV_apply, hmap1]
    have he2 : entropyRV Q (fun f : ι → G ↦ f p.2) = entropyPMF (ps p.2) := by
      rw [entropyRV_apply, hmap2]
    have heW : entropyRV Q (fun f : ι → G ↦ ∑ i, f i) =
        entropyPMF (Q.map fun f : ι → G ↦ ∑ i, f i) := rfl
    linarith only [hle, he1, he2, heW]
  have hsum_le := Finset.sum_le_sum hterm
  have hcard_off : ((Finset.offDiag (Finset.univ : Finset ι)).card : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have hsum_1 : ∑ _p ∈ Finset.offDiag (Finset.univ : Finset ι),
      entropyPMF (Q.map fun f : ι → G ↦ ∑ i, f i) =
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) *
        entropyPMF (Q.map fun f : ι → G ↦ ∑ i, f i) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_off]
  have hsum_rhs : ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
      (entropyPMF (Q.map fun f : ι → G ↦ ∑ i, f i) -
        (1 / 2 : ℝ) * entropyPMF (ps p.1) - (1 / 2 : ℝ) * entropyPMF (ps p.2)) =
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * multidistRV P X := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_1, sum_offDiag_fst (fun i ↦ entropyPMF (ps i)),
      sum_offDiag_snd (fun i ↦ entropyPMF (ps i)), multidistRV_apply, multidistPMF_eq hps]
    have hm0 : (Fintype.card ι : ℝ) ≠ 0 := by
      have : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
      exact this.ne'
    field_simp [hm0]
    ring
  linarith only [hsum_le, hsum_rhs]

/-- Signed version of `Lemma \label{lem:ruzsa-multi}` (i) via `\ref{rc-vii}`:
$\sum_{j \neq k} \mathrm{d}[X_j; -X_k] \le 3 m(m-1)\,\mathrm{D}[X_I]$. -/
theorem sum_ruzsaDist_neg_right_le_three_mul_multidist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) :
    ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
        ruzsaDistRV P (X p.1) P (fun ω ↦ -X p.2 ω) ≤
      3 * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * multidistRV P X := by
  have h1 := sum_ruzsaDist_neg_le_mul_multidist hm hP X
  have hle : ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
      ruzsaDistRV P (X p.1) P (fun ω ↦ -X p.2 ω) ≤
      3 * ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι), ruzsaDistRV P (X p.1) P (X p.2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦
      ruzsaDistRV_neg_right_le_three_mul hP (X p.1) hP (X p.2)
  linarith only [h1, hle]

/-- Second bound of `Lemma \label{lem:ruzsa-multi}` (ii):
$\sum_{j \in I} \mathrm{d}[X_j; X_j] \le 2m\,\mathrm{D}[X_I]$. -/
theorem sum_ruzsaDist_self_le_two_mul_multidist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) :
    ∑ j : ι, ruzsaDistRV P (X j) P (X j) ≤
      2 * (Fintype.card ι : ℝ) * multidistRV P X := by
  have h1 := sum_ruzsaDist_neg_le_mul_multidist hm hP X
  have hpair : ∀ p ∈ Finset.offDiag (Finset.univ : Finset ι),
      ruzsaDistRV P (X p.1) P (X p.1) ≤
        2 * ruzsaDistRV P (X p.1) P (X p.2) := by
    intro p _
    rw [ruzsaDistRV_apply, ruzsaDistRV_apply, ruzsaDistPMF_comm (P.map (X p.1)) (P.map (X p.2))]
    exact ruzsaDistPMF_self_le_two_mul (hP.map (X p.2)) (hP.map (X p.1))
  have hle2 : ((Fintype.card ι : ℝ) - 1) * ∑ j : ι, ruzsaDistRV P (X j) P (X j) ≤
      2 * (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * multidistRV P X) := by
    calc ((Fintype.card ι : ℝ) - 1) * ∑ j : ι, ruzsaDistRV P (X j) P (X j)
        = ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
            ruzsaDistRV P (X p.1) P (X p.1) :=
          (sum_offDiag_fst (fun j ↦ ruzsaDistRV P (X j) P (X j))).symm
      _ ≤ ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
            2 * ruzsaDistRV P (X p.1) P (X p.2) := Finset.sum_le_sum hpair
      _ = 2 * ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
            ruzsaDistRV P (X p.1) P (X p.2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * multidistRV P X) := by
            linarith only [h1]
  have hm1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm
    linarith only [this]
  nlinarith only [hle2, hm1]

/-- Third bound of `Lemma \label{lem:ruzsa-multi}` (iii):
if `(X_i)_{i ∈ I}` all have the same distribution, then
$\mathrm{D}[X_I] \le m\,\mathrm{d}[X_{j_0}; X_{j_0}]$. -/
theorem multidist_const_le_mul_ruzsaDist_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) (j₀ : ι)
    (heq : ∀ i, P.map (X i) = P.map (X j₀)) :
    multidistRV P X ≤ (Fintype.card ι : ℝ) * ruzsaDistRV P (X j₀) P (X j₀) := by
  let p₀ : PMF G := P.map (X j₀)
  have hp₀ : IsFinSupp p₀ := hP.map (X j₀)
  let q : Option ι → PMF G := fun _ ↦ p₀
  have hq : ∀ k, IsFinSupp (q k) := fun _ ↦ hp₀
  let Q := prodFinsetPMF hq
  have hQ : IsFinSupp Q := isFinSupp_prodFinsetPMF hq
  let X₀ : (Option ι → G) → G := fun f ↦ f none
  let Y : ι → (Option ι → G) → G := fun i f ↦ f (some i)
  have hInd_opt : AreJointlyIndepRV Q
      (fun k : Option Finset.univ ↦ Option.elim k X₀ (fun i ↦ Y i.1)) := by
    let e : Option Finset.univ ≃ Option ι :=
      { toFun := fun k ↦ Option.elim k none (fun i ↦ some i.1)
        invFun := fun k ↦ Option.elim k none (fun i ↦ some ⟨i, Finset.mem_univ i⟩)
        left_inv := fun k ↦ by cases k <;> rfl
        right_inv := fun k ↦ by cases k <;> rfl }
    have hfun : (fun k : Option Finset.univ ↦ Option.elim k X₀ (fun i ↦ Y i.1)) =
        (fun k : Option ι ↦ fun f : Option ι → G ↦ f k) ∘ e := by
      funext k
      cases k <;> rfl
    rw [hfun]
    exact (areJointlyIndepRV_prodFinsetPMF hq).reindex e
  have hkv := entropyRV_add_sum_sub_le hQ X₀ Y Finset.univ hInd_opt
  have hX₀_law : Q.map X₀ = p₀ := prodFinsetPMF_map_eval hq none
  have hY_law : ∀ i : ι, Q.map (Y i) = p₀ := fun i ↦ prodFinsetPMF_map_eval hq (some i)
  have hX₀_ent : entropyRV Q X₀ = entropyPMF p₀ := by
    rw [entropyRV_apply, hX₀_law]
  have hterm : ∀ i : ι, entropyRV Q (fun f ↦ X₀ f + Y i f) - entropyRV Q X₀ =
      ruzsaDistRV P (X j₀) P (X j₀) := by
    intro i
    have hind : AreIndepRV Q X₀ (Y i) :=
      prodFinsetPMF_indep_eval hq (by simp)
    have hd1 := ruzsaDistRV_eq_of_indep hind
    have hd2 : ruzsaDistRV Q X₀ Q (Y i) = ruzsaDistRV P (X j₀) P (X j₀) :=
      ruzsaDistRV_eq_of_map_eq hX₀_law (hY_law i)
    have hYi_ent : entropyRV Q (Y i) = entropyPMF p₀ := by
      rw [entropyRV_apply, hY_law i]
    linarith only [hd1, hd2, hX₀_ent, hYi_ent]
  have hsum_le : entropyRV Q (fun f ↦ ∑ i, Y i f) ≤
      entropyRV Q (fun f ↦ X₀ f + ∑ i, Y i f) := by
    let eSub : ι ≃ (Finset.univ.image (Option.some : ι → Option ι)) :=
      { toFun := fun i ↦ ⟨some i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
        left_inv := fun i ↦ Option.some.inj
          (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem (Option.some : ι → Option ι) (Finset.mem_univ i)))).2
        right_inv := fun u ↦ Subtype.ext
          (Classical.choose_spec (Finset.mem_image.mp u.2)).2 }
    have hraw := (prodFinsetPMF_indep_eval_finset hq (i₀ := none)
      (s := Finset.univ.image (Option.some : ι → Option ι)) (by simp)
      (fun x : G ↦ x) (fun v ↦ ∑ i : ι, v (eSub i))).symm
    have hind : AreIndepRV Q (fun f ↦ ∑ i, Y i f) X₀ := hraw
    have hle := (le_max_left _ _).trans (entropyRV_le_entropyRV_add_of_indep hQ hind)
    have hcomm : (fun f ↦ (∑ i, Y i f) + X₀ f) = (fun f ↦ X₀ f + ∑ i, Y i f) := by
      funext f; exact add_comm _ _
    rwa [hcomm] at hle
  have hY_joint : AreJointlyIndepRV Q Y := by
    intro g
    let eSub : ι ≃ (Finset.univ.image (Option.some : ι → Option ι)) :=
      { toFun := fun i ↦ ⟨some i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
        left_inv := fun i ↦ Option.some.inj
          (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem (Option.some : ι → Option ι) (Finset.mem_univ i)))).2
        right_inv := fun u ↦ Subtype.ext
          (Classical.choose_spec (Finset.mem_image.mp u.2)).2 }
    have hproj : Q.map (fun f i ↦ Y i f) = prodFinsetPMF (fun _ : ι ↦ hp₀) :=
      prodFinsetPMF_map_equiv_subset hq eSub
    rw [hproj, prodFinsetPMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hY_law i]
  have hmulti_Y : multidistRV Q Y = multidistRV P X :=
    multidistRV_eq_of_map_eq fun i ↦ (hY_law i).trans (heq i).symm
  rw [multidistRV_eq_of_jointIndep hQ hY_joint] at hmulti_Y
  have hsum_ent_Y : ∑ i : ι, entropyRV Q (Y i) = (Fintype.card ι : ℝ) * entropyPMF p₀ := by
    simp_rw [entropyRV_apply, hY_law, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
  rw [← hmulti_Y]
  have hrhs : ∑ i ∈ (Finset.univ : Finset ι),
      (entropyRV Q (fun f ↦ X₀ f + Y i f) - entropyRV Q X₀) =
      (Fintype.card ι : ℝ) * ruzsaDistRV P (X j₀) P (X j₀) := by
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hrhs] at hkv
  have havg : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, entropyRV Q (Y i) = entropyPMF p₀ := by
    rw [hsum_ent_Y, one_div, inv_mul_cancel_left₀ hcard_ne]
  linarith only [hkv, hsum_le, hX₀_ent, havg]

/-- Self-distance bound for sums (`\label{lem:cool-dist-fact}` (iii)) on `PMF`s:
if `|I| ≥ 2` and `p : ι → PMF G` are finitely supported, then
$\mathrm{d}[W; -W] \le 2\,\mathrm{D}[p_I]$ (written in the additive Ruzsa distance convention as
$\mathrm{d}[W; W] \le 2\,\mathrm{D}[p_I]$). -/
theorem ruzsaDistPMF_sum_neg_le_two_mul_multidist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {p : ι → PMF G} (hp : ∀ i, IsFinSupp (p i)) :
    ruzsaDistPMF ((prodFinsetPMF hp).map (fun x : ι → G ↦ ∑ i, x i))
      ((prodFinsetPMF hp).map (fun x : ι → G ↦ ∑ i, x i)) ≤
      2 * multidistPMF p := by
  classical
  let q : ι ⊕ ι → PMF G := Sum.elim p p
  have hq : ∀ u, IsFinSupp (q u) := fun u ↦ by
    cases u with
    | inl i => exact hp i
    | inr i => exact hp i
  let Q := prodFinsetPMF hq
  have hQ : IsFinSupp Q := isFinSupp_prodFinsetPMF hq
  let X : ι → (ι ⊕ ι → G) → G := fun i f ↦ f (Sum.inl i)
  let X' : ι → (ι ⊕ ι → G) → G := fun i f ↦ f (Sum.inr i)
  let W : (ι ⊕ ι → G) → G := fun f ↦ ∑ i, X i f
  let W' : (ι ⊕ ι → G) → G := fun f ↦ ∑ i, X' i f
  have hX_law : ∀ i : ι, Q.map (X i) = p i := fun i ↦ prodFinsetPMF_map_eval hq (Sum.inl i)
  have hX'_law : ∀ i : ι, Q.map (X' i) = p i := fun i ↦ prodFinsetPMF_map_eval hq (Sum.inr i)
  have hW_law : Q.map W = (prodFinsetPMF hp).map (fun x : ι → G ↦ ∑ i, x i) := by
    let eSub : ι ≃ (Finset.univ.image (Sum.inl : ι → ι ⊕ ι)) :=
      { toFun := fun i ↦ ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
        left_inv := fun i ↦ Sum.inl.inj
          (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem (Sum.inl : ι → ι ⊕ ι) (Finset.mem_univ i)))).2
        right_inv := fun u ↦ Subtype.ext
          (Classical.choose_spec (Finset.mem_image.mp u.2)).2 }
    have hproj : Q.map (fun f i ↦ X i f) = prodFinsetPMF hp :=
      prodFinsetPMF_map_equiv_subset hq eSub
    have hcomp : W = (fun x : ι → G ↦ ∑ i, x i) ∘ (fun f i ↦ X i f) := rfl
    rw [hcomp, ← PMF.map_comp, hproj]
  have hW'_law : Q.map W' = Q.map W := by
    let eswap : (ι ⊕ ι → G) → (ι ⊕ ι → G) := fun f u ↦ f (Sum.swap u)
    have hswap_Q : Q.map eswap = Q := by
      refine PMF.ext fun f ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (fun u ↦ f (Sum.swap u)) (fun g hg ↦ by
        have hne : f ≠ eswap g := fun h ↦ hg (funext fun u ↦ by
          have := congrFun h (Sum.swap u)
          simpa [eswap] using this.symm)
        split_ifs with h_eq
        · exact absurd h_eq hne
        · rfl)]
      have heq_f : f = eswap (fun u ↦ f (Sum.swap u)) := funext fun u ↦ by simp [eswap]
      split_ifs with h_eq
      · rw [show Q = prodFinsetPMF hq from rfl, prodFinsetPMF_apply, prodFinsetPMF_apply]
        have hq_swap : ∀ u : ι ⊕ ι, q u (f (Sum.swap u)) = q (Sum.swap u) (f (Sum.swap u)) := by
          intro u; cases u <;> rfl
        simp_rw [hq_swap]
        exact (Equiv.sumComm ι ι).prod_comp (fun u ↦ q u (f u))
      · exact absurd heq_f h_eq
    have hW'_comp : W' = W ∘ eswap := rfl
    rw [hW'_comp, ← PMF.map_comp, hswap_Q]
  have hWW' : AreIndepRV Q W W' := by
    have hd : Disjoint (Finset.univ.image (Sum.inl : ι → ι ⊕ ι))
        (Finset.univ.image (Sum.inr : ι → ι ⊕ ι)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨j, _, h⟩
      cases h
    have h := prodFinsetPMF_indep_disjoint hq hd
    have hW_eq : W = (fun g : (Finset.univ.image (Sum.inl : ι → ι ⊕ ι)) → G ↦
        ∑ i : ι, g ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘
        (fun (f : ι ⊕ ι → G) (u : (Finset.univ.image (Sum.inl : ι → ι ⊕ ι))) ↦ f u.1) := rfl
    have hW'_eq : W' = (fun g : (Finset.univ.image (Sum.inr : ι → ι ⊕ ι)) → G ↦
        ∑ i : ι, g ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘
        (fun (f : ι ⊕ ι → G) (u : (Finset.univ.image (Sum.inr : ι → ι ⊕ ι))) ↦ f u.1) := rfl
    rw [hW_eq, hW'_eq]
    exact h.comp _ _
  have hpair_bound : ∀ a b : ι, a ≠ b →
      entropyRV Q (fun f ↦ W f + W' f) ≤
        3 * entropyRV Q W - entropyPMF (p a) - entropyPMF (p b) := by
    intro a b hab
    have h1 : entropyRV Q (fun f ↦ W f + W' f) ≤
        entropyRV Q W + entropyRV Q (fun f ↦ X a f + W' f) - entropyRV Q (X a) := by
      have ha_ind : AreIndepRV Q (X a)
          (fun f ↦ ((∑ i ∈ Finset.univ.erase a, X i f), W' f)) := by
        have hd : Disjoint ({Sum.inl a} : Finset (ι ⊕ ι))
            ((Finset.univ.erase a).image Sum.inl ∪ Finset.univ.image Sum.inr) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_union]
          rintro (h | h)
          · rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
            exact (Finset.ne_of_mem_erase hi) (Sum.inl.inj heq)
          · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
            cases heq
        have h := prodFinsetPMF_indep_disjoint hq hd
        have hl : X a = (fun g : ({Sum.inl a} : Finset (ι ⊕ ι)) → G ↦
            g ⟨Sum.inl a, Finset.mem_singleton_self _⟩) ∘
            (fun (f : ι ⊕ ι → G) (u : ({Sum.inl a} : Finset (ι ⊕ ι))) ↦ f u.1) := rfl
        have hr : (fun f ↦ ((∑ i ∈ Finset.univ.erase a, X i f), W' f)) =
            (fun g : ((Finset.univ.erase a).image Sum.inl ∪ Finset.univ.image Sum.inr :
              Finset (ι ⊕ ι)) → G ↦
              ((∑ i : Finset.univ.erase a, g ⟨Sum.inl i.1,
                  Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2)⟩),
               (∑ i : ι, g ⟨Sum.inr i,
                  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))) ∘
              (fun (f : ι ⊕ ι → G) (u : ((Finset.univ.erase a).image Sum.inl ∪
                Finset.univ.image Sum.inr : Finset (ι ⊕ ι))) ↦ f u.1) := by
          funext f
          ext
          · exact (Finset.sum_coe_sort (Finset.univ.erase a) (fun i ↦ X i f)).symm
          · rfl
        rw [hl, hr]
        exact h.comp _ _
      have hy_ind : AreIndepRV Q (fun f ↦ ∑ i ∈ Finset.univ.erase a, X i f) W' := by
        have hd : Disjoint ((Finset.univ.erase a).image (Sum.inl : ι → ι ⊕ ι))
            (Finset.univ.image (Sum.inr : ι → ι ⊕ ι)) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hu2 with ⟨j, _, h⟩
          cases h
        have h := prodFinsetPMF_indep_disjoint hq hd
        have hl : (fun f ↦ ∑ i ∈ Finset.univ.erase a, X i f) =
            (fun g : ((Finset.univ.erase a).image (Sum.inl : ι → ι ⊕ ι)) → G ↦
              ∑ i : Finset.univ.erase a, g ⟨Sum.inl i.1, Finset.mem_image_of_mem _ i.2⟩) ∘
              (fun (f : ι ⊕ ι → G)
                (u : ((Finset.univ.erase a).image (Sum.inl : ι → ι ⊕ ι))) ↦ f u.1) := by
          funext f; exact (Finset.sum_coe_sort (Finset.univ.erase a) (fun i ↦ X i f)).symm
        have hr : W' = (fun g : (Finset.univ.image (Sum.inr : ι → ι ⊕ ι)) → G ↦
            ∑ i : ι, g ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘
            (fun (f : ι ⊕ ι → G) (u : (Finset.univ.image (Sum.inr : ι → ι ⊕ ι))) ↦ f u.1) := rfl
        rw [hl, hr]
        exact h.comp _ _
      have hkv1 := entropyRV_add_add_sub_le hQ ha_ind hy_ind
      have heq_l : (fun f ↦ X a f + (∑ i ∈ Finset.univ.erase a, X i f) + W' f) =
          (fun f ↦ W f + W' f) := by
        funext f
        congr 1
        exact Finset.add_sum_erase Finset.univ (fun i ↦ X i f) (Finset.mem_univ a)
      have heq_r : (fun f ↦ X a f + ∑ i ∈ Finset.univ.erase a, X i f) = W := by
        funext f
        exact Finset.add_sum_erase Finset.univ (fun i ↦ X i f) (Finset.mem_univ a)
      rw [heq_l, heq_r] at hkv1
      linarith only [hkv1]
    have h2 : entropyRV Q (fun f ↦ X a f + W' f) ≤
        entropyRV Q (fun f ↦ X a f + X' b f) + entropyRV Q W' - entropyRV Q (X' b) := by
      have hb_ind : AreIndepRV Q (X' b)
          (fun f ↦ (X a f, ∑ i ∈ Finset.univ.erase b, X' i f)) := by
        have hd : Disjoint ({Sum.inr b} : Finset (ι ⊕ ι))
            ({Sum.inl a} ∪ (Finset.univ.erase b).image Sum.inr) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_union]
          rintro (h | h)
          · simp at h
          · rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
            exact (Finset.ne_of_mem_erase hi) (Sum.inr.inj heq)
        have h := prodFinsetPMF_indep_disjoint hq hd
        have hl : X' b = (fun g : ({Sum.inr b} : Finset (ι ⊕ ι)) → G ↦
            g ⟨Sum.inr b, Finset.mem_singleton_self _⟩) ∘
            (fun (f : ι ⊕ ι → G) (u : ({Sum.inr b} : Finset (ι ⊕ ι))) ↦ f u.1) := rfl
        have hr : (fun f ↦ (X a f, ∑ i ∈ Finset.univ.erase b, X' i f)) =
            (fun g : ({Sum.inl a} ∪ (Finset.univ.erase b).image Sum.inr :
              Finset (ι ⊕ ι)) → G ↦
              (g ⟨Sum.inl a, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩,
               ∑ i : Finset.univ.erase b, g ⟨Sum.inr i.1,
                  Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)⟩)) ∘
              (fun (f : ι ⊕ ι → G) (u : ({Sum.inl a} ∪
                (Finset.univ.erase b).image Sum.inr : Finset (ι ⊕ ι))) ↦ f u.1) := by
          funext f
          ext
          · rfl
          · exact (Finset.sum_coe_sort (Finset.univ.erase b) (fun i ↦ X' i f)).symm
        rw [hl, hr]
        exact h.comp _ _
      have hy_ind : AreIndepRV Q (X a) (fun f ↦ ∑ i ∈ Finset.univ.erase b, X' i f) := by
        have hd : Disjoint ({Sum.inl a} : Finset (ι ⊕ ι))
            ((Finset.univ.erase b).image (Sum.inr : ι → ι ⊕ ι)) := by
          rw [Finset.disjoint_singleton_left]
          intro h
          rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
          cases heq
        have h := prodFinsetPMF_indep_disjoint hq hd
        have hl : X a = (fun g : ({Sum.inl a} : Finset (ι ⊕ ι)) → G ↦
            g ⟨Sum.inl a, Finset.mem_singleton_self _⟩) ∘
            (fun (f : ι ⊕ ι → G) (u : ({Sum.inl a} : Finset (ι ⊕ ι))) ↦ f u.1) := rfl
        have hr : (fun f ↦ ∑ i ∈ Finset.univ.erase b, X' i f) =
            (fun g : ((Finset.univ.erase b).image (Sum.inr : ι → ι ⊕ ι)) → G ↦
              ∑ i : Finset.univ.erase b, g ⟨Sum.inr i.1, Finset.mem_image_of_mem _ i.2⟩) ∘
              (fun (f : ι ⊕ ι → G)
                (u : ((Finset.univ.erase b).image (Sum.inr : ι → ι ⊕ ι))) ↦ f u.1) := by
          funext f; exact (Finset.sum_coe_sort (Finset.univ.erase b) (fun i ↦ X' i f)).symm
        rw [hl, hr]
        exact h.comp _ _
      have hkv2 := entropyRV_add_add_sub_le hQ hb_ind hy_ind
      have heq_l : (fun f ↦ X' b f + X a f + ∑ i ∈ Finset.univ.erase b, X' i f) =
          (fun f ↦ X a f + W' f) := by
        funext f
        have hs : X' b f + ∑ i ∈ Finset.univ.erase b, X' i f = W' f :=
          Finset.add_sum_erase Finset.univ (fun i ↦ X' i f) (Finset.mem_univ b)
        calc X' b f + X a f + ∑ i ∈ Finset.univ.erase b, X' i f
            = X a f + (X' b f + ∑ i ∈ Finset.univ.erase b, X' i f) := by abel
          _ = X a f + W' f := by rw [hs]
      have heq_r : (fun f ↦ X' b f + ∑ i ∈ Finset.univ.erase b, X' i f) = W' := by
        funext f
        exact Finset.add_sum_erase Finset.univ (fun i ↦ X' i f) (Finset.mem_univ b)
      have hcomm_ab : entropyRV Q (fun f ↦ X' b f + X a f) =
          entropyRV Q (fun f ↦ X a f + X' b f) := by
        congr 1; funext f; exact add_comm _ _
      rw [heq_l, heq_r, hcomm_ab] at hkv2
      linarith only [hkv2]
    have h3 : entropyRV Q (fun f ↦ X a f + X' b f) ≤ entropyRV Q W := by
      have hab_law : Q.map (fun f ↦ X a f + X' b f) = Q.map (fun f ↦ X a f + X b f) := by
        have hind1 : AreIndepRV Q (X a) (X' b) :=
          prodFinsetPMF_indep_eval hq Sum.inl_ne_inr
        have hind2 : AreIndepRV Q (X a) (X b) :=
          prodFinsetPMF_indep_eval hq (fun h ↦ hab (Sum.inl.inj h))
        rw [show (fun f ↦ X a f + X' b f) =
            (fun u : G × G ↦ u.1 + u.2) ∘ (fun f ↦ (X a f, X' b f)) from rfl,
          show (fun f ↦ X a f + X b f) =
            (fun u : G × G ↦ u.1 + u.2) ∘ (fun f ↦ (X a f, X b f)) from rfl,
          ← PMF.map_comp, ← PMF.map_comp, hind1, hind2, hX_law, hX'_law, hX_law]
      rw [entropyRV_apply, hab_law, ← entropyRV_apply]
      have hrest : AreIndepRV Q (fun f ↦ X a f + X b f)
          (fun f ↦ ∑ i ∈ Finset.univ \ ({a, b} : Finset ι), X i f) := by
        let s1 : Finset (ι ⊕ ι) := insert (Sum.inl a) {Sum.inl b}
        let s2 : Finset (ι ⊕ ι) := (Finset.univ \ ({a, b} : Finset ι)).image Sum.inl
        have hd : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu2 with ⟨i, hi, rfl⟩
          simp only [s1, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at hu1
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hi
          rcases hu1 with rfl | rfl
          · exact hi.1 rfl
          · exact hi.2 rfl
        have h := prodFinsetPMF_indep_disjoint hq hd
        have hl : (fun f ↦ X a f + X b f) =
            (fun g : s1 → G ↦
              g ⟨Sum.inl a, Finset.mem_insert_self _ _⟩ +
                g ⟨Sum.inl b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) ∘
              (fun (f : ι ⊕ ι → G) (u : s1) ↦ f u.1) := rfl
        have hr : (fun f ↦ ∑ i ∈ Finset.univ \ ({a, b} : Finset ι), X i f) =
            (fun g : s2 → G ↦
              ∑ i : ↑(Finset.univ \ ({a, b} : Finset ι)),
                g ⟨Sum.inl i.1, Finset.mem_image_of_mem _ i.2⟩) ∘
              (fun (f : ι ⊕ ι → G) (u : s2) ↦ f u.1) := by
          funext f
          exact (Finset.sum_coe_sort (Finset.univ \ ({a, b} : Finset ι)) (fun i ↦ X i f)).symm
        rw [hl, hr]
        exact h.comp _ _
      have hle := (le_max_left _ _).trans (entropyRV_le_entropyRV_add_of_indep hQ hrest)
      have hsum_all : (fun f ↦ (X a f + X b f) +
          ∑ i ∈ Finset.univ \ ({a, b} : Finset ι), X i f) = W := by
        funext f
        have hsub : ({a, b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hsdiff := Finset.sum_sdiff (f := fun i ↦ X i f) hsub
        rw [Finset.sum_pair hab, add_comm] at hsdiff
        exact hsdiff
      rwa [hsum_all] at hle
    have hW'_ent : entropyRV Q W' = entropyRV Q W := by rw [entropyRV_apply, hW'_law]; rfl
    have hXa_ent : entropyRV Q (X a) = entropyPMF (p a) := by rw [entropyRV_apply, hX_law]
    have hX'b_ent : entropyRV Q (X' b) = entropyPMF (p b) := by rw [entropyRV_apply, hX'_law]
    linarith only [h1, h2, h3, hW'_ent, hXa_ent, hX'b_ent]
  have hsum_off : ∑ u ∈ Finset.offDiag (Finset.univ : Finset ι),
      entropyRV Q (fun f ↦ W f + W' f) ≤
      ∑ u ∈ Finset.offDiag (Finset.univ : Finset ι),
        (3 * entropyRV Q W - entropyPMF (p u.1) - entropyPMF (p u.2)) :=
    Finset.sum_le_sum fun u hu ↦ hpair_bound u.1 u.2 (Finset.mem_offDiag.mp hu).2.2
  have hcard_off : ((Finset.offDiag (Finset.univ : Finset ι)).card : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have hlhs_off : ∑ _u ∈ Finset.offDiag (Finset.univ : Finset ι),
      entropyRV Q (fun f ↦ W f + W' f) =
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) *
        entropyRV Q (fun f ↦ W f + W' f) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_off]
  have hrhs_off : ∑ u ∈ Finset.offDiag (Finset.univ : Finset ι),
      (3 * entropyRV Q W - entropyPMF (p u.1) - entropyPMF (p u.2)) =
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) *
        (entropyRV Q W + 2 * multidistPMF p) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_off]
    rw [sum_offDiag_fst (fun i ↦ entropyPMF (p i)),
      sum_offDiag_snd (fun i ↦ entropyPMF (p i)), multidistPMF_eq hp]
    have hW_ent : entropyRV Q W =
        entropyPMF ((prodFinsetPMF hp).map fun x : ι → G ↦ ∑ i, x i) := by
      rw [entropyRV_apply, hW_law]
    rw [hW_ent]
    have hm0 : (Fintype.card ι : ℝ) ≠ 0 := by
      have : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card ι)
      exact this.ne'
    field_simp [hm0]
    ring
  have hpos_off : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm
    nlinarith only [this]
  have hWW'_le : entropyRV Q (fun f ↦ W f + W' f) ≤ entropyRV Q W + 2 * multidistPMF p := by
    nlinarith only [hsum_off, hlhs_off, hrhs_off, hpos_off]
  have hdist_W : ruzsaDistPMF ((prodFinsetPMF hp).map fun x : ι → G ↦ ∑ i, x i)
      ((prodFinsetPMF hp).map fun x : ι → G ↦ ∑ i, x i) =
      entropyRV Q (fun f ↦ W f + W' f) - entropyRV Q W := by
    have hd := ruzsaDistRV_eq_of_indep hWW'
    have hW'_ent : entropyRV Q W' = entropyRV Q W := by rw [entropyRV_apply, hW'_law]; rfl
    rw [ruzsaDistRV_apply, hW'_law, hW_law] at hd
    linarith only [hd, hW'_ent]
  linarith only [hWW'_le, hdist_W]

/-- Self-distance bound for sums (`\label{lem:cool-dist-fact}` (iii)) for random variables:
if `|I| ≥ 2` and `X : ι → Ω → G` are jointly independent, then
$\mathrm{d}[W; -W] \le 2\,\mathrm{D}[X_I]$ (written in the additive Ruzsa distance convention as
$\mathrm{d}[W; W] \le 2\,\mathrm{D}[X_I]$). -/
theorem ruzsaDistRV_sum_neg_le_two_mul_multidist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G}
    (hInd : AreJointlyIndepRV P X) :
    ruzsaDistRV P (fun ω ↦ ∑ i, X i ω) P (fun ω ↦ ∑ i, X i ω) ≤
      2 * multidistRV P X := by
  let hp : ∀ i, IsFinSupp (P.map (X i)) := fun i ↦ hP.map (X i)
  have hlaw : (P.map fun ω i ↦ X i ω) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [hInd f, prodFinsetPMF_apply]
  have hsum : P.map (fun ω ↦ ∑ i, X i ω) =
      (prodFinsetPMF hp).map (fun x : ι → G ↦ ∑ i, x i) := by
    rw [← hlaw, PMF.map_comp]
    rfl
  rw [ruzsaDistRV_apply, hsum, multidistRV_apply]
  exact ruzsaDistPMF_sum_neg_le_two_mul_multidist hm hp

/-- Signed version of `Lemma \label{lem:cool-dist-fact}` (iii) via `\ref{rc-vii}`:
if `|I| ≥ 2` and `X : ι → Ω → G` are jointly independent, then
$\mathrm{d}[W; -W] \le 6\,\mathrm{D}[X_I]$ for $W = \sum_{i \in I} X_i$. -/
theorem ruzsaDistRV_sum_neg_right_le_six_mul_multidist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G}
    (hInd : AreJointlyIndepRV P X) :
    ruzsaDistRV P (fun ω ↦ ∑ i, X i ω) P (fun ω ↦ -∑ i, X i ω) ≤
      6 * multidistRV P X := by
  have h1 := ruzsaDistRV_neg_right_le_three_mul hP (fun ω ↦ ∑ i, X i ω) hP (fun ω ↦ ∑ i, X i ω)
  have h2 := ruzsaDistRV_sum_neg_le_two_mul_multidist hm hP hInd
  linarith only [h1, h2]

end RuzsaMultiBounds

section ConditionalMultidist

variable {Ω G α : Type*} [AddCommGroup G]

/-- Conditional multidistance `\eqref{multi-def-cond}` of a finite tuple of `G`-valued random
variables `X : ι → Ω → G` given `Y : ι → Ω → α` on `(Ω, P)`:
$\mathrm{D}[X_I \mid Y_I] := \mathbf{H}\!\left[\sum_{i \in I} \tilde{X}_i \,\middle|\,
(\tilde{Y}_j)_{j \in I}\right] -
\frac{1}{|I|} \sum_{i \in I} \mathbf{H}[\tilde{X}_i \mid \tilde{Y}_i]$,
where $(\tilde{X}_i, \tilde{Y}_i)_{i \in I}$ are independent copies of $(X_i, Y_i)_{i \in I}$
(totalized to `0` if some `(X i, Y i)` has infinite support). -/
noncomputable def condMultidistRV {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PMF Ω) (X : ι → Ω → G) (Y : ι → Ω → α) : ℝ :=
  @dite ℝ (∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω))) (Classical.propDecidable _)
    (fun hp ↦
      let P_ind := prodFinsetPMF hp
      condEntropyRV P_ind (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) -
        (1 / (Fintype.card ι : ℝ)) * ∑ i, condEntropyRV P (X i) (Y i))
    (fun _ ↦ 0)

/-- Definitional unfolding of `condMultidistRV` when all pairs `(X i, Y i)` have finite support. -/
lemma condMultidistRV_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} {X : ι → Ω → G} {Y : ι → Ω → α}
    (hp : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω))) :
    condMultidistRV P X Y =
      condEntropyRV (prodFinsetPMF hp) (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) -
        (1 / (Fintype.card ι : ℝ)) * ∑ i, condEntropyRV P (X i) (Y i) := by
  classical
  simp [condMultidistRV, hp]

/-- Equal coordinatewise joint pushforward laws yield equal `condMultidistRV`. -/
lemma condMultidistRV_eq_of_map_eq {Ω₁ Ω₂ ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ : PMF Ω₁} {X₁ : ι → Ω₁ → G} {Y₁ : ι → Ω₁ → α}
    {P₂ : PMF Ω₂} {X₂ : ι → Ω₂ → G} {Y₂ : ι → Ω₂ → α}
    (h : ∀ i, (P₁.map fun ω ↦ (X₁ i ω, Y₁ i ω)) = (P₂.map fun ω ↦ (X₂ i ω, Y₂ i ω))) :
    condMultidistRV P₁ X₁ Y₁ = condMultidistRV P₂ X₂ Y₂ := by
  classical
  have hiff : (∀ i, IsFinSupp (P₁.map fun ω ↦ (X₁ i ω, Y₁ i ω))) ↔
      (∀ i, IsFinSupp (P₂.map fun ω ↦ (X₂ i ω, Y₂ i ω))) := by
    simp [h]
  by_cases hp1 : ∀ i, IsFinSupp (P₁.map fun ω ↦ (X₁ i ω, Y₁ i ω))
  · have hp2 : ∀ i, IsFinSupp (P₂.map fun ω ↦ (X₂ i ω, Y₂ i ω)) := hiff.mp hp1
    rw [condMultidistRV_eq hp1, condMultidistRV_eq hp2]
    have hprod : prodFinsetPMF hp1 = prodFinsetPMF hp2 := by
      refine PMF.ext fun f ↦ ?_
      simp only [prodFinsetPMF_apply, h]
    rw [hprod]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ condEntropyRV_eq_of_map_eq (h i)
  · have hp2 : ¬ ∀ i, IsFinSupp (P₂.map fun ω ↦ (X₂ i ω, Y₂ i ω)) := fun h2 ↦ hp1 (hiff.mpr h2)
    simp [condMultidistRV, hp1, hp2]

/-- When `(X i, Y i)_{i ∈ I}` are jointly independent on a finitely supported `(Ω, P)`,
`condMultidistRV P X Y` simplifies directly to
$\mathbf{H}\!\left[\sum_{i \in I} X_i \,\middle|\, (Y_j)_{j \in I}\right] -
\frac{1}{|I|} \sum_{i \in I} \mathbf{H}[X_i \mid Y_i]$. -/
theorem condMultidistRV_eq_of_jointIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G} {Y : ι → Ω → α}
    (hInd : AreJointlyIndepRV P (fun i ω ↦ (X i ω, Y i ω))) :
    condMultidistRV P X Y =
      condEntropyRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ Y i ω) -
        (1 / (Fintype.card ι : ℝ)) * ∑ i, condEntropyRV P (X i) (Y i) := by
  let hp : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω)) := fun i ↦ hP.map _
  have hlaw : (P.map fun ω i ↦ (X i ω, Y i ω)) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [hInd f, prodFinsetPMF_apply]
  have hjoint : ((prodFinsetPMF hp).map fun f : ι → G × α ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) =
      (P.map fun ω ↦ (∑ i, X i ω, fun i ↦ Y i ω)) := by
    rw [← hlaw, PMF.map_comp]
    rfl
  rw [condMultidistRV_eq hp, condEntropyRV_eq_of_map_eq hjoint]

/-- Fiber decomposition of conditional multidistance (`\eqref{multi-def-cond-alt}`):
$\mathrm{D}[X_I \mid Y_I] = \sum_{(y_i)_{i \in I}} \left(\prod_{i \in I} p_{Y_i}(y_i)\right)
\mathrm{D}[(X_i \mid Y_i = y_i)_{i \in I}]$. -/
theorem condMultidistRV_eq_sum_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) (Y : ι → Ω → α) :
    condMultidistRV P X Y =
      ∑ y ∈ Fintype.piFinset (fun i ↦ (hP.map (Y i)).toFinset),
        (∏ i, ((P.map (Y i)) (y i)).toReal) *
          multidistPMF (fun i ↦
            @dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support) (Classical.propDecidable _)
              (fun hy ↦ (P.filter ((Y i) ⁻¹' {y i}) hy).map (X i))
              (fun _ ↦ PMF.pure 0)) := by
  classical
  let hp : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω)) := fun i ↦ hP.map _
  let hpY : ∀ i, IsFinSupp (P.map (Y i)) := fun i ↦ hP.map (Y i)
  let P_ind := prodFinsetPMF hp
  have hP_ind : IsFinSupp P_ind := isFinSupp_prodFinsetPMF hp
  let S_ind : (ι → G × α) → G := fun f ↦ ∑ i, (f i).1
  let Y_ind : (ι → G × α) → (ι → α) := fun f i ↦ (f i).2
  let sY : Finset (ι → α) := Fintype.piFinset fun i ↦ (hpY i).toFinset
  have hY_ind_law : P_ind.map Y_ind = prodFinsetPMF hpY := by
    have h1 := prodFinsetPMF_map_coord hp (fun _ (p : G × α) ↦ p.2)
    have h2 : (fun i : ι ↦ (P.map fun ω ↦ (X i ω, Y i ω)).map Prod.snd) =
        (fun i : ι ↦ P.map (Y i)) := by
      funext i
      rw [PMF.map_comp]
      rfl
    refine h1.trans ?_
    congr 1
  have hfin_Y : (hP_ind.map Y_ind).toFinset = sY := by
    ext y
    rw [(hP_ind.map Y_ind).mem_toFinset, PMF.mem_support_iff, hY_ind_law, prodFinsetPMF_apply]
    simp only [sY, Fintype.mem_piFinset]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · by_contra hi
      have hi0 : (P.map (Y i)) (y i) = 0 :=
        ((P.map (Y i)).apply_eq_zero_iff (y i)).mpr fun hm ↦ hi ((hpY i).mem_toFinset.mpr hm)
      exact h (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
    · intro hprod0
      rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi0⟩
      exact ((P.map (Y i)).mem_support_iff (y i)).1 ((hpY i).mem_toFinset.mp (h i)) hi0
  have hfib_S := condEntropyRV_eq_sum_fiber_of_isFinSupp hP_ind S_ind Y_ind
  rw [hfin_Y] at hfib_S
  have hy_supp : ∀ y ∈ sY, ∀ i : ι, ∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support := by
    intro y hy i
    have hmem : y i ∈ (hpY i).toFinset := Fintype.mem_piFinset.mp hy i
    have hy0 : (P.map (Y i)) (y i) ≠ 0 :=
      ((P.map (Y i)).mem_support_iff (y i)).mp ((hpY i).mem_toFinset.mp hmem)
    obtain ⟨ω, hω, hYω⟩ := (PMF.mem_support_map_iff (Y i) P (y i)).1
      (((P.map (Y i)).mem_support_iff (y i)).2 hy0)
    exact ⟨ω, hYω, hω⟩
  have hsum_one : ∀ i : ι, ∑ yi ∈ (hpY i).toFinset, ((P.map (Y i)) yi).toReal = 1 := by
    intro i
    have h1 : ∑' yi : α, ((P.map (Y i)) yi).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun yi ↦ (P.map (Y i)).apply_ne_top yi,
        (P.map (Y i)).tsum_coe, ENNReal.toReal_one]
    rw [← h1, tsum_eq_sum (s := (hpY i).toFinset) (L := .unconditional _) (fun yi hyi ↦ by
      have hy0 : (P.map (Y i)) yi = 0 :=
        ((P.map (Y i)).apply_eq_zero_iff yi).mpr fun hm ↦ hyi ((hpY i).mem_toFinset.mpr hm)
      simp [hy0])]
  have hfib_each : ∀ i : ι, condEntropyRV P (X i) (Y i) =
      ∑ y ∈ sY, (∏ j : ι, ((P.map (Y j)) (y j)).toReal) *
        entropyPMF (@dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support)
          (Classical.propDecidable _)
          (fun hy ↦ (P.filter ((Y i) ⁻¹' {y i}) hy).map (X i))
          (fun _ ↦ PMF.pure 0)) := by
    intro i
    rw [condEntropyRV_eq_sum_fiber_of_isFinSupp hP (X i) (Y i)]
    let e : (hpY i).toFinset × (∀ j : {j : ι // j ≠ i}, (hpY j.1).toFinset) ≃ sY :=
      { toFun := fun ⟨yi, yrest⟩ ↦ ⟨fun j ↦ if hj : j = i then yi.1 else (yrest ⟨j, hj⟩).1, by
          simp only [sY, Fintype.mem_piFinset]
          intro j
          split_ifs with hj
          · exact hj ▸ yi.2
          · exact (yrest ⟨j, hj⟩).2⟩
        invFun := fun y ↦
          ⟨⟨y.1 i, by
            have hy := y.2; simp only [sY, Fintype.mem_piFinset] at hy; exact hy i⟩,
           fun j ↦ ⟨y.1 j.1, by
            have hy := y.2; simp only [sY, Fintype.mem_piFinset] at hy; exact hy j.1⟩⟩
        left_inv := fun ⟨yi, yrest⟩ ↦ Prod.ext (Subtype.ext (by simp))
          (funext fun j ↦ Subtype.ext (by simp [j.2]))
        right_inv := fun y ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]) }
    rw [← Finset.sum_coe_sort sY, ← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, ↓reduceDIte]
    have hterm_prod : ∀ (yi : (hpY i).toFinset)
        (yrest : ∀ j : {j : ι // j ≠ i}, (hpY j.1).toFinset),
        (∏ j : ι, ((P.map (Y j)) (if hj : j = i then yi.1 else (yrest ⟨j, hj⟩).1)).toReal) *
          entropyPMF (@dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {yi.1}, ω ∈ P.support)
            (Classical.propDecidable _)
            (fun hy ↦ (P.filter ((Y i) ⁻¹' {yi.1}) hy).map (X i))
            (fun _ ↦ PMF.pure 0)) =
        (((P.map (Y i)) yi.1).toReal *
          entropyPMF (@dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {yi.1}, ω ∈ P.support)
            (Classical.propDecidable _)
            (fun hy ↦ (P.filter ((Y i) ⁻¹' {yi.1}) hy).map (X i))
            (fun _ ↦ PMF.pure 0))) *
        ∏ j : {j : ι // j ≠ i}, ((P.map (Y j.1)) (yrest j).1).toReal := by
      intro yi yrest
      have hprod_split : (∏ j : ι,
          ((P.map (Y j)) (if hj : j = i then yi.1 else (yrest ⟨j, hj⟩).1)).toReal) =
          ((P.map (Y i)) yi.1).toReal *
            ∏ j : {j : ι // j ≠ i}, ((P.map (Y j.1)) (yrest j).1).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceDIte]
        congr 1
        let eErase : {j : ι // j ≠ i} ≃ Finset.univ.erase i :=
          { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        have hcoe := (Finset.prod_coe_sort (M := ℝ) (Finset.univ.erase i)
          (fun j : ι ↦
            ((P.map (Y j)) (if hj : j = i then yi.1 else (yrest ⟨j, hj⟩).1)).toReal)).symm
        rw [hcoe, ← eErase.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [eErase, j.2]
      rw [hprod_split]
      ring
    simp_rw [hterm_prod, ← Finset.mul_sum]
    have hrest_one : ∑ yrest : ∀ j : {j : ι // j ≠ i}, (hpY j.1).toFinset,
        ∏ j : {j : ι // j ≠ i}, ((P.map (Y j.1)) (yrest j).1).toReal = 1 := by
      rw [← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (b : (hpY j.1).toFinset) ↦
        ((P.map (Y j.1)) b.1).toReal)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [Finset.sum_coe_sort (hpY j.1).toFinset fun b ↦ ((P.map (Y j.1)) b).toReal]
      exact hsum_one j.1
    simp_rw [hrest_one, mul_one]
    rw [Finset.sum_coe_sort (hpY i).toFinset fun y ↦
      ((P.map (Y i)) y).toReal *
        entropyPMF (@dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {y}, ω ∈ P.support)
          (Classical.propDecidable _)
          (fun hy ↦ (P.filter ((Y i) ⁻¹' {y}) hy).map (X i))
          (fun _ ↦ PMF.pure 0))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy_ex : ∃ ω ∈ (Y i) ⁻¹' {y}, ω ∈ P.support
    · simp only [hy_ex, ↓reduceDIte]
    · simp only [hy_ex, ↓reduceDIte]
      have hy0 : (P.map (Y i)) y = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro ω
        by_cases hω : y = Y i ω
        · have hP0 : P ω = 0 := (P.apply_eq_zero_iff ω).mpr fun hm ↦ hy_ex ⟨ω, hω.symm, hm⟩
          simp [hω, hP0]
        · simp [hω]
      simp [hy0]
  rw [condMultidistRV_eq hp, hfib_S]
  have hsum_i : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, condEntropyRV P (X i) (Y i) =
      ∑ y ∈ sY, (∏ j : ι, ((P.map (Y j)) (y j)).toReal) *
        ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
          entropyPMF (@dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support)
            (Classical.propDecidable _)
            (fun hy ↦ (P.filter ((Y i) ⁻¹' {y i}) hy).map (X i))
            (fun _ ↦ PMF.pure 0))) := by
    simp_rw [hfib_each, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_i, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_all := hy_supp y hy
  have hy_ind_ne : ∃ f ∈ Y_ind ⁻¹' {y}, f ∈ P_ind.support := by
    refine ⟨fun i ↦ (X i (hy_all i).choose, y i), rfl, ?_⟩
    rw [PMF.mem_support_iff, show P_ind = prodFinsetPMF hp from rfl, prodFinsetPMF_apply]
    intro h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨i, _, hi0⟩
    obtain ⟨hY_eq, hω_supp⟩ := (hy_all i).choose_spec
    have hmem_i : (X i (hy_all i).choose, y i) ∈ (P.map fun ω ↦ (X i ω, Y i ω)).support := by
      rw [PMF.mem_support_map_iff]
      exact ⟨(hy_all i).choose, hω_supp, Prod.ext rfl hY_eq⟩
    exact ((P.map fun ω ↦ (X i ω, Y i ω)).mem_support_iff _).1 hmem_i hi0
  simp only [hy_ind_ne, ↓reduceDIte]
  have hweight : ((P_ind.map Y_ind) y).toReal = ∏ i : ι, ((P.map (Y i)) (y i)).toReal := by
    rw [hY_ind_law, prodFinsetPMF_apply, ENNReal.toReal_prod]
  let q_fib : ι → PMF G := fun i ↦
    @dite (PMF G) (∃ ω ∈ (Y i) ⁻¹' {y i}, ω ∈ P.support) (Classical.propDecidable _)
      (fun hy' ↦ (P.filter ((Y i) ⁻¹' {y i}) hy').map (X i))
      (fun _ ↦ PMF.pure 0)
  have hq_fib : ∀ i, IsFinSupp (q_fib i) := fun i ↦ by
    dsimp only [q_fib]
    simp only [hy_all i, ↓reduceDIte]
    exact (hP.filter _ (hy_all i)).map (X i)
  have hfib_law : ((P_ind.filter (Y_ind ⁻¹' {y}) hy_ind_ne).map S_ind) =
      (prodFinsetPMF hq_fib).map (fun x : ι → G ↦ ∑ i, x i) := by
    have hproj_x : ((P_ind.filter (Y_ind ⁻¹' {y}) hy_ind_ne).map fun f i ↦ (f i).1) =
        prodFinsetPMF hq_fib := by
      refine PMF.ext fun x ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (fun i ↦ (x i, y i)) (fun f hf ↦ by
        by_cases hx : x = fun i ↦ (f i).1
        · have hy_ne : f ∉ Y_ind ⁻¹' {y} := fun hmem ↦ hf (funext fun i ↦
            Prod.ext (congrFun hx i).symm (congrFun hmem i))
          split_ifs with h_eq
          · rw [PMF.filter_apply, Set.indicator_of_notMem hy_ne, zero_mul]
          · exact absurd hx h_eq
        · split_ifs with h_eq
          · exact absurd h_eq hx
          · rfl)]
      have hx_eq : x = fun i ↦ ((x i, y i)).1 := rfl
      have hy_mem_pre : (fun i ↦ (x i, y i)) ∈ Y_ind ⁻¹' {y} := rfl
      split_ifs with h_eq
      · rw [PMF.filter_apply, Set.indicator_of_mem hy_mem_pre]
        have hdenom : (∑' a : ι → G × α, (Y_ind ⁻¹' {y}).indicator (⇑P_ind) a) =
            (P_ind.map Y_ind) y := by
          rw [PMF.map_apply]
          refine tsum_congr fun f ↦ ?_
          by_cases hf : f ∈ Y_ind ⁻¹' {y}
          · have hyf : y = Y_ind f := hf.symm
            rw [Set.indicator_of_mem hf]; simp [hyf]
          · have hyf : y ≠ Y_ind f := fun h ↦ hf h.symm
            rw [Set.indicator_of_notMem hf]; simp [hyf]
        rw [hdenom, hY_ind_law, show P_ind = prodFinsetPMF hp from rfl,
          prodFinsetPMF_apply, prodFinsetPMF_apply, prodFinsetPMF_apply]
        have hy_s : y ∈ prodFinsetSupp hpY := hy
        by_cases hx_supp : x ∈ prodFinsetSupp hq_fib
        · have hprod_ne : (∏ i : ι, (P.map (Y i)) (y i)) ≠ 0 := by
            intro h0
            rcases Finset.prod_eq_zero_iff.mp h0 with ⟨i, _, hi0⟩
            exact ((P.map (Y i)).mem_support_iff (y i)).1
              ((hpY i).mem_toFinset.mp (Fintype.mem_piFinset.mp hy_s i)) hi0
          have hprod_ntop : (∏ i : ι, (P.map (Y i)) (y i)) ≠ ⊤ :=
            ENNReal.prod_ne_top fun i _ ↦ (P.map (Y i)).apply_ne_top (y i)
          have hcoord_mul : ∀ i : ι,
              (P.map fun ω ↦ (X i ω, Y i ω)) (x i, y i) =
                (P.map (Y i)) (y i) * q_fib i (x i) := fun i ↦ by
            dsimp only [q_fib]
            simp only [hy_all i, ↓reduceDIte, PMF.map_apply, PMF.filter_apply]
            have hdenom_i : (∑' a : Ω, ((Y i) ⁻¹' {y i}).indicator (⇑P) a) =
                (P.map (Y i)) (y i) := by
              rw [PMF.map_apply]
              refine tsum_congr fun ω ↦ ?_
              by_cases hω : ω ∈ (Y i) ⁻¹' {y i}
              · rw [Set.indicator_of_mem hω]; simp [show y i = Y i ω from hω.symm]
              · rw [Set.indicator_of_notMem hω]; simp [show y i ≠ Y i ω from fun h ↦ hω h.symm]
            rw [hdenom_i]
            have hpull : (∑' ω : Ω, if x i = X i ω then
                ((Y i) ⁻¹' {y i}).indicator (⇑P) ω * ((P.map (Y i)) (y i))⁻¹ else 0) =
                (∑' ω : Ω, if x i = X i ω then ((Y i) ⁻¹' {y i}).indicator (⇑P) ω else 0) *
                  ((P.map (Y i)) (y i))⁻¹ := by
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun ω ↦ ?_
              by_cases hxω : x i = X i ω <;> simp [hxω]
            rw [hpull, ← mul_assoc,
              show (∑' a : Ω, if y i = Y i a then P a else 0) = (P.map (Y i)) (y i) from
                (PMF.map_apply _ _ _).symm, mul_right_comm,
              ENNReal.mul_inv_cancel (by
                have hm := Fintype.mem_piFinset.mp hy_s i
                exact ((P.map (Y i)).mem_support_iff (y i)).1 ((hpY i).mem_toFinset.mp hm))
                ((P.map (Y i)).apply_ne_top (y i)), one_mul]
            refine tsum_congr fun ω ↦ ?_
            by_cases hxω : x i = X i ω <;> by_cases hyω : ω ∈ (Y i) ⁻¹' {y i}
            · rw [Set.indicator_of_mem hyω]; simp [hxω, show y i = Y i ω from hyω.symm]
            · rw [Set.indicator_of_notMem hyω]; simp [hxω, show y i ≠ Y i ω from fun h ↦ hyω h.symm]
            · simp [hxω]
            · simp [hxω]
          simp only [hcoord_mul, Finset.prod_mul_distrib]
          rw [mul_right_comm, ENNReal.mul_inv_cancel hprod_ne hprod_ntop, one_mul]
        · have hzero_prod : (∏ i : ι, q_fib i (x i)) = 0 := by
            rw [← prodFinsetPMF_apply hq_fib]
            exact prodFinsetPMF_zero hq_fib x hx_supp
          rcases Finset.prod_eq_zero_iff.mp hzero_prod with ⟨i₀, _, hi₀⟩
          dsimp only [q_fib] at hi₀
          simp only [hy_all i₀, ↓reduceDIte, PMF.map_apply, PMF.filter_apply] at hi₀
          have hzero_num : (P.map fun ω ↦ (X i₀ ω, Y i₀ ω)) (x i₀, y i₀) = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]
            rw [tsum_eq_zero_iff] at hi₀
            intro ω
            have hω0 := hi₀ ω
            by_cases hxω : x i₀ = X i₀ ω <;> by_cases hyω : ω ∈ (Y i₀) ⁻¹' {y i₀}
            · rw [Set.indicator_of_mem hyω] at hω0
              simp only [hxω, show y i₀ = Y i₀ ω from hyω.symm, ↓reduceIte, mul_eq_zero,
                ENNReal.inv_eq_zero] at hω0 ⊢
              rcases hω0 with hP0 | htop
              · exact hP0
              · exfalso
                have hle : (∑' a : Ω, ((Y i₀) ⁻¹' {y i₀}).indicator (⇑P) a) ≤ ∑' a : Ω, P a :=
                  tsum_le_tsum fun a ↦ Set.indicator_apply_le fun _ ↦ le_rfl
                rw [show y i₀ = Y i₀ ω from hyω.symm, P.tsum_coe, htop] at hle
                exact not_le_of_gt ENNReal.one_lt_top hle
            · simp [show y i₀ ≠ Y i₀ ω from fun h ↦ hyω h.symm]
            · simp [hxω]
            · simp [hxω]
          rw [hzero_prod, Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_num, zero_mul]
      · exact absurd hx_eq h_eq
    have hcomp_s : S_ind =
        (fun x : ι → G ↦ ∑ i, x i) ∘ (fun f : ι → G × α ↦ fun i ↦ (f i).1) := rfl
    rw [hcomp_s, ← PMF.map_comp, hproj_x]
  rw [hweight, hfib_law, multidistPMF_eq hq_fib]
  ring

/-- Nonnegativity of `condMultidistRV` for nonempty finite tuples on finitely supported `(Ω, P)`. -/
theorem condMultidistRV_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) (Y : ι → Ω → α) :
    0 ≤ condMultidistRV P X Y := by
  classical
  rw [condMultidistRV_eq_sum_fiber hP X Y]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ?_
  refine multidistPMF_nonneg fun i ↦ ?_
  split_ifs with hy
  · exact (hP.filter _ hy).map (X i)
  · exact isFinSupp_pure 0

/-- Reindexing `condMultidistRV` along an equivalence `e : ι' ≃ ι` leaves it invariant. -/
theorem condMultidistRV_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (P : PMF Ω) (X : ι → Ω → G) (Y : ι → Ω → α) (e : ι' ≃ ι) :
    condMultidistRV P (fun j ↦ X (e j)) (fun j ↦ Y (e j)) = condMultidistRV P X Y := by
  classical
  have hiff_supp : (∀ j, IsFinSupp (P.map fun ω ↦ (X (e j) ω, Y (e j) ω))) ↔
      (∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω))) :=
    ⟨fun h i ↦ by simpa using h (e.symm i), fun h j ↦ h (e j)⟩
  by_cases hp : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω))
  · have hp' : ∀ j, IsFinSupp (P.map fun ω ↦ (X (e j) ω, Y (e j) ω)) := fun j ↦ hp (e j)
    let φ : (ι' → G × α) → (ι → G × α) := fun g i ↦ g (e.symm i)
    have hmap_prod : (prodFinsetPMF hp').map φ = prodFinsetPMF hp := by
      refine PMF.ext fun f ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (fun j ↦ f (e j)) (fun g hg ↦ by
        have hne : f ≠ φ g := fun heq ↦ hg (funext fun j ↦ by
          have := congrFun heq (e j)
          simpa [φ] using this.symm)
        split_ifs with h_eq
        · exact absurd h_eq hne
        · rfl)]
      have heq_f : f = φ (fun j ↦ f (e j)) := funext fun i ↦ by simp [φ]
      split_ifs with h_eq
      · rw [prodFinsetPMF_apply, prodFinsetPMF_apply]
        exact e.prod_comp (fun i ↦ (P.map fun ω ↦ (X i ω, Y i ω)) (f i))
      · exact absurd heq_f h_eq
    let ψ : (ι' → α) → (ι → α) := fun y i ↦ y (e.symm i)
    have hψ_inj : Function.Injective ψ := fun y₁ y₂ h ↦ funext fun j ↦ by
      have := congrFun h (e j)
      simpa [ψ] using this
    have hmap_joint : ((prodFinsetPMF hp').map fun g : ι' → G × α ↦
        (∑ j, (g j).1, ψ (fun j ↦ (g j).2))) =
        ((prodFinsetPMF hp).map fun f : ι → G × α ↦
          (∑ i, (f i).1, fun i ↦ (f i).2)) := by
      rw [← hmap_prod, PMF.map_comp]
      congr 1
      funext g
      ext
      · exact (e.symm.sum_comp fun j ↦ (g j).1).symm
      · rfl
    have hce_eq : condEntropyRV (prodFinsetPMF hp') (fun g ↦ ∑ j, (g j).1) (fun g j ↦ (g j).2) =
        condEntropyRV (prodFinsetPMF hp) (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) := by
      have h1 : condEntropyRV (prodFinsetPMF hp') (fun g ↦ ∑ j, (g j).1) (fun g j ↦ (g j).2) =
          condEntropyRV (prodFinsetPMF hp') (fun g ↦ ∑ j, (g j).1)
            (fun g ↦ ψ (fun j ↦ (g j).2)) := by
        rw [condEntropyRV_apply, condEntropyRV_apply]
        have h_num : entropyRV (prodFinsetPMF hp')
            (fun g ↦ (∑ j, (g j).1, fun j ↦ (g j).2)) =
            entropyRV (prodFinsetPMF hp')
              (fun g ↦ (∑ j, (g j).1, ψ (fun j ↦ (g j).2))) := by
          rw [show (fun g : ι' → G × α ↦ (∑ j, (g j).1, ψ (fun j ↦ (g j).2))) =
              (Prod.map id ψ) ∘ (fun g ↦ (∑ j, (g j).1, fun j ↦ (g j).2)) from rfl]
          exact (entropyRV_comp_of_injOn _ (isFinSupp_prodFinsetPMF hp')
            (Function.injective_id.prodMap hψ_inj).injOn).symm
        have h_den : entropyRV (prodFinsetPMF hp') (fun g j ↦ (g j).2) =
            entropyRV (prodFinsetPMF hp') (fun g ↦ ψ (fun j ↦ (g j).2)) := by
          rw [show (fun g : ι' → G × α ↦ ψ (fun j ↦ (g j).2)) =
              ψ ∘ (fun g j ↦ (g j).2) from rfl]
          exact (entropyRV_comp_of_injOn _ (isFinSupp_prodFinsetPMF hp') hψ_inj.injOn).symm
        rw [h_num, h_den]
      rw [h1]
      exact condEntropyRV_eq_of_map_eq hmap_joint
    have hsum_ce : ∑ j : ι', condEntropyRV P (X (e j)) (Y (e j)) =
        ∑ i : ι, condEntropyRV P (X i) (Y i) :=
      e.sum_comp (fun i ↦ condEntropyRV P (X i) (Y i))
    rw [condMultidistRV_eq hp', condMultidistRV_eq hp, hce_eq, hsum_ce, Fintype.card_congr e]
  · have hp' : ¬ ∀ j, IsFinSupp (P.map fun ω ↦ (X (e j) ω, Y (e j) ω)) := fun h ↦
      hp (hiff_supp.mp h)
    simp [condMultidistRV, hp, hp']

/-- Conditioning multidistance on a `Subsingleton`-valued tuple equals unconditional
multidistance. -/
theorem condMultidistRV_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton α]
    (P : PMF Ω) (X : ι → Ω → G) (Y : ι → Ω → α) :
    condMultidistRV P X Y = multidistRV P X := by
  classical
  have hiff_supp : (∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω))) ↔
      (∀ i, IsFinSupp (P.map (X i))) := by
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have h1 : (P.map fun ω ↦ (X i ω, Y i ω)).map Prod.fst = P.map (X i) := by
        rw [PMF.map_comp]; rfl
      exact h1 ▸ (h i).map Prod.fst
    · have hinj : Function.Injective (Prod.fst : G × α → G) := fun p q hpq ↦
        Prod.ext hpq (Subsingleton.elim _ _)
      have h1 : (P.map fun ω ↦ (X i ω, Y i ω)).support ⊆
          Prod.fst ⁻¹' (P.map (X i)).support := by
        intro p hp_mem
        rw [PMF.mem_support_map_iff] at hp_mem
        obtain ⟨ω, hω, rfl⟩ := hp_mem
        exact (PMF.mem_support_map_iff (X i) P (X i ω)).2 ⟨ω, hω, rfl⟩
      exact ((h i).preimage hinj.injOn).subset h1
  by_cases hpX : ∀ i, IsFinSupp (P.map (X i))
  · have hpXY : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω)) := hiff_supp.mpr hpX
    have hce_i : ∀ i : ι, condEntropyRV P (X i) (Y i) = entropyRV P (X i) := by
      intro i
      rw [condEntropyRV_apply]
      have hfst : entropyRV P (fun ω ↦ (X i ω, Y i ω)) = entropyRV P (X i) := by
        have hinj : Function.Injective (Prod.fst : G × α → G) := fun p q hpq ↦
          Prod.ext hpq (Subsingleton.elim _ _)
        have hmap_fst : (P.map fun ω ↦ (X i ω, Y i ω)).map Prod.fst = P.map (X i) := by
          rw [PMF.map_comp]; rfl
        rw [entropyRV_apply, entropyRV_apply, ← hmap_fst]
        exact (entropyPMF_map_of_injOn (hpXY i) hinj.injOn).symm
      have hY0 : entropyRV P (Y i) = 0 := by
        have hle := entropyPMF_le_log_card (p := P.map (Y i))
          (s := ((hpXY i).map Prod.snd).toFinset)
          (fun y hy ↦ by
            have h1 : (P.map fun ω ↦ (X i ω, Y i ω)).map Prod.snd = P.map (Y i) := by
              rw [PMF.map_comp]; rfl
            exact ((hpXY i).map Prod.snd).mem_toFinset.mpr (by rw [h1]; exact hy))
        have hcard1 : ((hpXY i).map Prod.snd).toFinset.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a _ b _
          exact Subsingleton.elim a b
        have hcard_eq1 : ((hpXY i).map Prod.snd).toFinset.card = 1 := by
          obtain ⟨y₀, hy₀⟩ := (P.map (Y i)).support_nonempty
          have h1 : (P.map fun ω ↦ (X i ω, Y i ω)).map Prod.snd = P.map (Y i) := by
            rw [PMF.map_comp]; rfl
          exact le_antisymm hcard1
            (Finset.one_le_card.mpr ⟨y₀, ((hpXY i).map Prod.snd).mem_toFinset.mpr (h1.symm ▸ hy₀)⟩)
        rw [hcard_eq1, Nat.cast_one, Real.log_one] at hle
        exact le_antisymm hle (entropyRV_nonneg P (Y i))
      linarith only [hfst, hY0]
    let P_ind := prodFinsetPMF hpXY
    have hP_ind : IsFinSupp P_ind := isFinSupp_prodFinsetPMF hpXY
    have hce_sum : condEntropyRV P_ind (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) =
        entropyRV P_ind (fun f ↦ ∑ i, (f i).1) := by
      rw [condEntropyRV_apply]
      have hfst : entropyRV P_ind (fun f ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) =
          entropyRV P_ind (fun f ↦ ∑ i, (f i).1) := by
        have hinj : Function.Injective (Prod.fst : G × (ι → α) → G) := fun p q hpq ↦
          Prod.ext hpq (Subsingleton.elim _ _)
        rw [show entropyRV P_ind (fun f ↦ ∑ i, (f i).1) =
            entropyRV P_ind (Prod.fst ∘ fun f ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) from rfl]
        exact (entropyRV_comp_of_injOn P_ind hP_ind hinj.injOn).symm
      have hY0 : entropyRV P_ind (fun f i ↦ (f i).2) = 0 := by
        have hle := entropyPMF_le_log_card (p := P_ind.map fun f i ↦ (f i).2)
          (s := (hP_ind.map fun f i ↦ (f i).2).toFinset)
          (fun y hy ↦ (hP_ind.map _).mem_toFinset.mpr hy)
        have hcard1 : (hP_ind.map fun f i ↦ (f i).2).toFinset.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a _ b _
          exact Subsingleton.elim a b
        have hcard_eq1 : (hP_ind.map fun f i ↦ (f i).2).toFinset.card = 1 := by
          obtain ⟨y₀, hy₀⟩ := (P_ind.map fun f i ↦ (f i).2).support_nonempty
          exact le_antisymm hcard1
            (Finset.one_le_card.mpr ⟨y₀, (hP_ind.map _).mem_toFinset.mpr hy₀⟩)
        rw [hcard_eq1, Nat.cast_one, Real.log_one] at hle
        exact le_antisymm hle (entropyRV_nonneg P_ind _)
      linarith only [hfst, hY0]
    have hproj_X : P_ind.map (fun f : ι → G × α ↦ fun i ↦ (f i).1) = prodFinsetPMF hpX := by
      have h1 := prodFinsetPMF_map_coord hpXY (fun _ (p : G × α) ↦ p.1)
      convert h1 using 2
      funext i
      rw [PMF.map_comp]
      rfl
    have hsum_ent : entropyRV P_ind (fun f ↦ ∑ i, (f i).1) =
        entropyPMF ((prodFinsetPMF hpX).map fun x : ι → G ↦ ∑ i, x i) := by
      rw [← hproj_X, PMF.map_comp, entropyRV_apply]
      rfl
    rw [condMultidistRV_eq hpXY, hce_sum, hsum_ent, multidistRV_apply, multidistPMF_eq hpX]
    simp_rw [hce_i]
    rfl
  · have hpXY : ¬ ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω)) := fun h ↦ hpX (hiff_supp.mp h)
    simp [condMultidistRV, multidistRV, multidistPMF, hpX, hpXY]

end ConditionalMultidist

end Papers.arxiv_2404_02244

end
