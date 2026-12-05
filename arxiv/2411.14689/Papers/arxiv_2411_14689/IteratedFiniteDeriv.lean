module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, Bryan Dawson,
   "Hyperreal differentiation with an idempotent ultrafilter", arXiv:2411.14689,
   https://arxiv.org/abs/2411.14689v1, DOI: https://doi.org/10.4115/jla.2024.16.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14689.FiniteCalculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4 (Part 2): Iterated Hyperreals and Differentiating by [rm_γ]

Formalization of the second half of Section 4 (`main.tex:791–914`) and Subsection 4.2
(*Differentiating by `[rm_γ]`*, `main.tex:1022–1175`) of Samuel Allen Alexander and Bryan Dawson,
*"Hyperreal differentiation with an idempotent ultrafilter"* (`arXiv:2411.14689`), in Lean with
standard Lean axioms.

This module develops the iterated hyperreal ring `IteratedHyperreal q` and its ring isomorphism
`iteratedHyperrealEquiv q` with `Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·))`, proves
well-definedness of the hyperreal finite derivative `hyperFiniteDeriv` (and its product-hyperreal
counterpart `hyperFiniteDerivProd`) over an idempotent ultrafilter `q` on `ℕ+`, characterizes the
kernel of `hyperFiniteDeriv` via `q`-a.e. `Ω`-periodicity alongside a non-constant counterexample,
and constructs the `[rm_γ]`-differentiation operator `D_γ` (`dGammaDeriv`, `hyperDGammaDeriv`)
satisfying the chain-rule identity `D_γ [f ∘ rm_γ] = [f' ∘ rm_γ]`.

## Main declarations

- `Papers.arxiv_2411_14689.IteratedHyperreal`, `Papers.arxiv_2411_14689.ofHyperSeq`,
  `Papers.arxiv_2411_14689.ofHyperSeq_def`, `Papers.arxiv_2411_14689.ofHyperSeq_eq_iff`,
  `Papers.arxiv_2411_14689.iteratedHyperrealEquiv`,
  `Papers.arxiv_2411_14689.iteratedHyperrealEquiv_ofHyperSeq_ofPNatFun`: iterated hyperreals and
  identification with the product-ultrafilter hyperreals.
- `Papers.arxiv_2411_14689.seqFiniteDeriv`, `Papers.arxiv_2411_14689.seqFiniteDeriv_def`,
  `Papers.arxiv_2411_14689.iterated_seqFiniteDeriv_eq_of_germ_eq`,
  `Papers.arxiv_2411_14689.iterated_finiteDeriv_eq_of_germ_eq`,
  `Papers.arxiv_2411_14689.hyperFiniteDeriv`,
  `Papers.arxiv_2411_14689.hyperFiniteDeriv_ofPNatFun`,
  `Papers.arxiv_2411_14689.hyperFiniteDerivProd`,
  `Papers.arxiv_2411_14689.hyperFiniteDerivProd_def`,
  `Papers.arxiv_2411_14689.hyperFiniteDerivProd_ofPNatFun`: well-definedness of `Δ` on
  `PNatHyperreal q` into `IteratedHyperreal q` and the product hyperreals.
- `Papers.arxiv_2411_14689.IsQAeConst`, `Papers.arxiv_2411_14689.isQAeConst_def`,
  `Papers.arxiv_2411_14689.IsQAeOmegaPeriodic`,
  `Papers.arxiv_2411_14689.isQAeOmegaPeriodic_def`,
  `Papers.arxiv_2411_14689.hyperFiniteDeriv_eq_zero_iff`,
  `Papers.arxiv_2411_14689.hyperFiniteDeriv_eq_zero_of_isQAeConst`,
  `Papers.arxiv_2411_14689.exists_hyperFiniteDeriv_eq_zero_not_isQAeConst`: kernel of
  `hyperFiniteDeriv` and non-constant flat counterexample.
- `Papers.arxiv_2411_14689.exists_periodic_eqOn_pnat`,
  `Papers.arxiv_2411_14689.HasDGammaDeriv`, `Papers.arxiv_2411_14689.hasDGammaDeriv_def`,
  `Papers.arxiv_2411_14689.dGammaDeriv`, `Papers.arxiv_2411_14689.dGammaDeriv_def`,
  `Papers.arxiv_2411_14689.HasHyperDGammaDeriv`,
  `Papers.arxiv_2411_14689.hasHyperDGammaDeriv_def`,
  `Papers.arxiv_2411_14689.hyperDGammaDeriv`,
  `Papers.arxiv_2411_14689.hyperDGammaDeriv_def`,
  `Papers.arxiv_2411_14689.hasHyperDGammaDeriv_ofPNatFun_iff`,
  `Papers.arxiv_2411_14689.hyperDGammaDeriv_ofPNatFun`,
  `Papers.arxiv_2411_14689.hasHyperDGammaDeriv_comp_rm`,
  `Papers.arxiv_2411_14689.hyperDGammaDeriv_comp_rm`,
  `Papers.arxiv_2411_14689.hyperDGammaDeriv_example`: differentiating by `[rm_γ]`.

## Source correspondence

- `main.tex` (`main.tex:791–914, 1022–1175`):
  - `\label{hyperhyperrealsdefn}`: `IteratedHyperreal`, `ofHyperSeq`.
  - `\label{iteratedultrafilterremark}`: `iteratedHyperrealEquiv`,
    `iteratedHyperrealEquiv_ofHyperSeq_ofPNatFun`.
  - `\label{secondmainthm}`: `iterated_seqFiniteDeriv_eq_of_germ_eq`,
    `iterated_finiteDeriv_eq_of_germ_eq`.
  - `\label{welldefdfinitederivcorollary}`: `hyperFiniteDeriv`, `hyperFiniteDeriv_ofPNatFun`,
    `hyperFiniteDerivProd`, `hyperFiniteDerivProd_ofPNatFun`.
  - `\label{counterexampleflatthm}`: `IsQAeConst`, `IsQAeOmegaPeriodic`,
    `hyperFiniteDeriv_eq_zero_iff`, `hyperFiniteDeriv_eq_zero_of_isQAeConst`,
    `exists_hyperFiniteDeriv_eq_zero_not_isQAeConst`.
  - Periodic agreement lemma (`main.tex:1035–1040`): `exists_periodic_eqOn_pnat`.
  - `\label{Dgammadefn}`: `HasDGammaDeriv`, `dGammaDeriv`.
  - `\label{factorthroughstdefn}`: `HasHyperDGammaDeriv`, `hyperDGammaDeriv`.
  - Well-definedness of `D_γ` (`main.tex:1095–1099`): `hasHyperDGammaDeriv_ofPNatFun_iff`,
    `hyperDGammaDeriv_ofPNatFun`.
  - `\label{dimensionstheorem}`: `hasHyperDGammaDeriv_comp_rm`, `hyperDGammaDeriv_comp_rm`.
  - Example (`main.tex:1157–1162`): `hyperDGammaDeriv_example`.

## Formalization notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2411_14689

/-! ### Iterated Hyperreals and Well-Definedness of `hyperFiniteDeriv` -/

private lemma int_mul_irrational_add_int_eq_zero {γ : ℝ} (hirr : Irrational γ) (a b : ℤ)
    (h : (a : ℝ) * γ + (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
    exact ⟨rfl, h⟩
  · exfalso
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hγ : γ = ((-b : ℤ) : ℝ) / ((a : ℤ) : ℝ) := by
      rw [eq_div_iff ha', Int.cast_neg]
      linarith
    exact hirr.ne_rational (-b) a hγ

/-- The iterated hyperreal ring `⟦f⟧` of `q`-germs of sequences `ℕ+ → PNatHyperreal q`. -/
abbrev IteratedHyperreal (q : Ultrafilter ℕ+) : Type :=
  Filter.Germ (q : Filter ℕ+) (PNatHyperreal q)

/-- Embeds a sequence `f : ℕ+ → PNatHyperreal q` into `IteratedHyperreal q`. -/
@[expose]
def ofHyperSeq (q : Ultrafilter ℕ+) (f : ℕ+ → PNatHyperreal q) : IteratedHyperreal q :=
  (f : Filter.Germ (q : Filter ℕ+) (PNatHyperreal q))

/-- Definitional unfolding of `ofHyperSeq`. -/
theorem ofHyperSeq_def (q : Ultrafilter ℕ+) (f : ℕ+ → PNatHyperreal q) :
    ofHyperSeq q f = (f : Filter.Germ (q : Filter ℕ+) (PNatHyperreal q)) :=
  rfl

/-- Equality of embedded hyperreal sequences in `IteratedHyperreal q` is eventual equality
along `q`. -/
@[simp, grind =]
theorem ofHyperSeq_eq_iff (q : Ultrafilter ℕ+) (f g : ℕ+ → PNatHyperreal q) :
    ofHyperSeq q f = ofHyperSeq q g ↔ ∀ᶠ n : ℕ+ in q, f n = g n :=
  Filter.Germ.coe_eq

private lemma eventually_bind_pair_iff {q : Ultrafilter ℕ+} {P : ℕ+ × ℕ+ → Prop} :
    (∀ᶠ p : ℕ+ × ℕ+ in (q.bind fun n ↦ q.map (n, ·)), P p) ↔
      ∀ᶠ n : ℕ+ in q, ∀ᶠ m : ℕ+ in q, P (n, m) :=
  Iff.rfl

/-- Ring isomorphism identifying `IteratedHyperreal q` with the hyperreals over the filter product
`q.bind (fun n ↦ q.map (n, ·))`. -/
noncomputable def iteratedHyperrealEquiv (q : Ultrafilter ℕ+) :
    IteratedHyperreal q ≃+* Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·)) :=
  let toIter : Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·)) → IteratedHyperreal q :=
    fun x ↦ Filter.Germ.liftOn x
      (fun H ↦ ofHyperSeq q (fun n : ℕ+ ↦ ofPNatFun q (fun m : ℕ+ ↦ H (n, m))))
      (fun H₁ H₂ h ↦ by
        dsimp only
        rw [ofHyperSeq_eq_iff]
        refine (eventually_bind_pair_iff.mp h).mono fun n hn ↦ ?_
        exact (ofPNatFun_eq_iff q _ _).mpr hn)
  let toProd : IteratedHyperreal q → Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·)) :=
    fun x ↦ Filter.Germ.liftOn x
      (fun F ↦ Filter.Germ.HyperrealOn.ofFun (q.bind fun n ↦ q.map (n, ·))
        (fun p : ℕ+ × ℕ+ ↦
          @Quotient.out (ℕ+ → ℝ) (Filter.germSetoid (q : Filter ℕ+) ℝ) (F p.1) p.2))
      (fun F₁ F₂ h ↦ by
        dsimp only
        rw [Filter.Germ.ofFun_eq_iff, eventually_bind_pair_iff]
        refine h.mono fun n hn ↦ Filter.Eventually.of_forall fun m ↦ ?_
        rw [hn])
  RingEquiv.symm
    { toFun := toIter
      invFun := toProd
      left_inv := fun x ↦ Filter.Germ.inductionOn x fun H ↦ by
        change Filter.Germ.HyperrealOn.ofFun (q.bind fun n ↦ q.map (n, ·))
          (fun p : ℕ+ × ℕ+ ↦
            @Quotient.out (ℕ+ → ℝ) (Filter.germSetoid (q : Filter ℕ+) ℝ)
              (ofPNatFun q (fun m : ℕ+ ↦ H (p.1, m))) p.2) =
          Filter.Germ.HyperrealOn.ofFun (q.bind fun n ↦ q.map (n, ·)) H
        rw [Filter.Germ.ofFun_eq_iff, eventually_bind_pair_iff]
        refine Filter.Eventually.of_forall fun n ↦ ?_
        have hout :
            (@Quotient.out (ℕ+ → ℝ) (Filter.germSetoid (q : Filter ℕ+) ℝ)
              (ofPNatFun q (fun m : ℕ+ ↦ H (n, m))) : PNatHyperreal q) =
              ofPNatFun q (fun m : ℕ+ ↦ H (n, m)) :=
          @Quotient.out_eq (ℕ+ → ℝ) (Filter.germSetoid (q : Filter ℕ+) ℝ) _
        exact Filter.Germ.coe_eq.mp hout
      right_inv := fun x ↦ Filter.Germ.inductionOn x fun F ↦ by
        change ofHyperSeq q
          (fun n : ℕ+ ↦ ofPNatFun q (fun m : ℕ+ ↦
            @Quotient.out (ℕ+ → ℝ) (Filter.germSetoid (q : Filter ℕ+) ℝ) (F n) m)) =
          ofHyperSeq q F
        rw [ofHyperSeq_eq_iff]
        refine Filter.Eventually.of_forall fun n ↦ ?_
        exact @Quotient.out_eq (ℕ+ → ℝ) (Filter.germSetoid (q : Filter ℕ+) ℝ) (F n)
      map_mul' := fun x y ↦ Filter.Germ.inductionOn₂ x y fun H₁ H₂ ↦ rfl
      map_add' := fun x y ↦ Filter.Germ.inductionOn₂ x y fun H₁ H₂ ↦ rfl }

/-- Evaluation of `iteratedHyperrealEquiv q` on an iterated sequence germ. -/
@[simp]
theorem iteratedHyperrealEquiv_ofHyperSeq_ofPNatFun (q : Ultrafilter ℕ+) (H : ℕ+ → ℕ+ → ℝ) :
    iteratedHyperrealEquiv q (ofHyperSeq q (fun n : ℕ+ ↦ ofPNatFun q (H n))) =
      Filter.Germ.HyperrealOn.ofFun (q.bind fun n ↦ q.map (n, ·)) (fun p ↦ H p.1 p.2) := by
  apply (iteratedHyperrealEquiv q).symm.injective
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- The sequence finite derivative `n ↦ [m ↦ f (n + m) - f n]` for `f : ℕ+ → ℝ`. -/
@[expose]
noncomputable def seqFiniteDeriv (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) (n : ℕ+) :
    PNatHyperreal q :=
  ofPNatFun q (fun m : ℕ+ ↦ f (n + m) - f n)

/-- Definitional unfolding of `seqFiniteDeriv`. -/
theorem seqFiniteDeriv_def (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) (n : ℕ+) :
    seqFiniteDeriv q f n = ofPNatFun q (fun m : ℕ+ ↦ f (n + m) - f n) :=
  rfl

/-- For an idempotent ultrafilter `q` on `ℕ+`, if `f` and `g` represent the same hyperreal in
`PNatHyperreal q`, then their sequence finite derivatives represent the same element in
`IteratedHyperreal q`. -/
theorem iterated_seqFiniteDeriv_eq_of_germ_eq {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f g : ℕ+ → ℝ} (hfg : ofPNatFun q f = ofPNatFun q g) :
    ofHyperSeq q (seqFiniteDeriv q f) = ofHyperSeq q (seqFiniteDeriv q g) := by
  rw [ofHyperSeq_eq_iff]
  let S : Set ℕ+ := {n : ℕ+ | f n = g n}
  have hS : S ∈ q := (ofPNatFun_eq_iff q f g).mp hfg
  have hS_sub : {n : ℕ+ | setSubPNat S n ∈ q} ∈ q := (isIdempotentPNat_def q).mp hq S |>.mp hS
  filter_upwards [Filter.inter_mem hS hS_sub] with n ⟨hnS, hSn⟩
  rw [seqFiniteDeriv_def, seqFiniteDeriv_def, ofPNatFun_eq_iff]
  filter_upwards [hSn] with m hm
  have hfn : f n = g n := hnS
  have hfnm : f (n + m) = g (n + m) := hm
  rw [hfn, hfnm]

/-- For an idempotent ultrafilter `q` on `ℕ+` and real functions `f, g : ℝ → ℝ`, if `[f|_{ℕ+}] =
[g|_{ℕ+}]` in `PNatHyperreal q`, then `⟦Δ f|_{ℕ+}⟧ = ⟦Δ g|_{ℕ+}⟧` in `IteratedHyperreal q`. -/
theorem iterated_finiteDeriv_eq_of_germ_eq {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f g : ℝ → ℝ}
    (hfg : ofPNatFun q (fun n : ℕ+ ↦ f n) = ofPNatFun q (fun n : ℕ+ ↦ g n)) :
    ofHyperSeq q (fun n : ℕ+ ↦ finiteDeriv q f n) =
      ofHyperSeq q (fun n : ℕ+ ↦ finiteDeriv q g n) := by
  have hseq : ∀ h : ℝ → ℝ,
      (fun n : ℕ+ ↦ finiteDeriv q h n) = seqFiniteDeriv q (fun n : ℕ+ ↦ h n) := by
    intro h
    ext n
    rw [finiteDeriv_eq_ofPNatFun, seqFiniteDeriv_def]
    congr 1
    ext m
    push_cast
    rfl
  rw [hseq f, hseq g]
  exact iterated_seqFiniteDeriv_eq_of_germ_eq hq hfg

/-- Well-defined hyperreal finite derivative `Δ : PNatHyperreal q → IteratedHyperreal q` for an
idempotent ultrafilter `q` on `ℕ+`. -/
noncomputable def hyperFiniteDeriv {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q) :
    PNatHyperreal q → IteratedHyperreal q :=
  fun x ↦ Filter.Germ.liftOn x (fun f ↦ ofHyperSeq q (seqFiniteDeriv q f))
    (fun _ _ h ↦ iterated_seqFiniteDeriv_eq_of_germ_eq hq ((ofPNatFun_eq_iff q _ _).mpr h))

/-- Evaluation of `hyperFiniteDeriv hq` on an embedded sequence `ofPNatFun q f`. -/
@[simp, grind =]
theorem hyperFiniteDeriv_ofPNatFun {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q) (f : ℕ+ → ℝ) :
    hyperFiniteDeriv hq (ofPNatFun q f) = ofHyperSeq q (seqFiniteDeriv q f) := by
  rfl

/-- The hyperreal finite derivative `Δ : PNatHyperreal q → *ℝ_{q × q}` valued in the filter
product hyperreals `Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·))`. -/
noncomputable def hyperFiniteDerivProd {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    (x : PNatHyperreal q) : Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·)) :=
  iteratedHyperrealEquiv q (hyperFiniteDeriv hq x)

/-- Definitional unfolding of `hyperFiniteDerivProd`. -/
theorem hyperFiniteDerivProd_def {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    (x : PNatHyperreal q) :
    hyperFiniteDerivProd hq x = iteratedHyperrealEquiv q (hyperFiniteDeriv hq x) := by
  rfl

/-- Evaluation of `hyperFiniteDerivProd hq` on an embedded sequence `ofPNatFun q f` in the
filter product hyperreals `Filter.Germ.HyperrealOn (q.bind fun n ↦ q.map (n, ·))`. -/
@[simp, grind =]
theorem hyperFiniteDerivProd_ofPNatFun {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    (f : ℕ+ → ℝ) :
    hyperFiniteDerivProd hq (ofPNatFun q f) =
      Filter.Germ.HyperrealOn.ofFun (q.bind fun n ↦ q.map (n, ·))
        (fun p : ℕ+ × ℕ+ ↦ f (p.1 + p.2) - f p.1) := by
  rw [hyperFiniteDerivProd_def, hyperFiniteDeriv_ofPNatFun]
  exact iteratedHyperrealEquiv_ofHyperSeq_ofPNatFun q (fun n m ↦ f (n + m) - f n)

/-! ### Kernel of `hyperFiniteDeriv` and Non-Constant Counterexample -/

/-- A sequence `f : ℕ+ → ℝ` is `q`-a.e. constant if there exists `r : ℝ` such that
`{n : ℕ+ | f n = r} ∈ q`. -/
@[expose]
def IsQAeConst (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) : Prop :=
  ∃ r : ℝ, {n : ℕ+ | f n = r} ∈ q

/-- Definitional unfolding of `IsQAeConst`. -/
theorem isQAeConst_def (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    IsQAeConst q f ↔ ∃ r : ℝ, {n : ℕ+ | f n = r} ∈ q :=
  Iff.rfl

/-- A sequence `f : ℕ+ → ℝ` is `q`-a.e. `Ω`-periodic if
`{n : ℕ+ | [m ↦ f (n + m)]_q = [f n]_q} ∈ q`. -/
@[expose]
def IsQAeOmegaPeriodic (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) : Prop :=
  {n : ℕ+ | ofPNatFun q (fun m : ℕ+ ↦ f (n + m)) = Filter.Germ.ofReal q (f n)} ∈ q

/-- Definitional unfolding of `IsQAeOmegaPeriodic`. -/
theorem isQAeOmegaPeriodic_def (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    IsQAeOmegaPeriodic q f ↔
      {n : ℕ+ | ofPNatFun q (fun m : ℕ+ ↦ f (n + m)) = Filter.Germ.ofReal q (f n)} ∈ q :=
  Iff.rfl

/-- For any `[f] : PNatHyperreal q`, `Δ [f] = 0` iff `f` is `q`-a.e. `Ω`-periodic. -/
theorem hyperFiniteDeriv_eq_zero_iff {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    (f : ℕ+ → ℝ) :
    hyperFiniteDeriv hq (ofPNatFun q f) = 0 ↔ IsQAeOmegaPeriodic q f := by
  change ofHyperSeq q (seqFiniteDeriv q f) = ofHyperSeq q (fun _ ↦ 0) ↔ _
  rw [ofHyperSeq_eq_iff, isQAeOmegaPeriodic_def]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [seqFiniteDeriv_def, ← ofPNatFun_const q (f n)]
  change (ofPNatFun q (fun m : ℕ+ ↦ f (n + m) - f n) = ofPNatFun q 0) ↔
    (ofPNatFun q (fun m : ℕ+ ↦ f (n + m)) = ofPNatFun q (fun _ ↦ f n))
  rw [ofPNatFun_eq_iff, ofPNatFun_eq_iff]
  simp only [Pi.zero_apply, sub_eq_zero]

/-- If `f : ℕ+ → ℝ` is `q`-a.e. constant, then `Δ [f] = 0`. -/
theorem hyperFiniteDeriv_eq_zero_of_isQAeConst {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {f : ℕ+ → ℝ} (hf : IsQAeConst q f) :
    hyperFiniteDeriv hq (ofPNatFun q f) = 0 := by
  obtain ⟨r, hr⟩ := hf
  have hconst : ofPNatFun q f = ofPNatFun q (fun _ ↦ r) :=
    (ofPNatFun_eq_iff q f (fun _ ↦ r)).mpr hr
  rw [hconst, hyperFiniteDeriv_ofPNatFun]
  change ofHyperSeq q (seqFiniteDeriv q (fun _ ↦ r)) = ofHyperSeq q (fun _ ↦ 0)
  rw [ofHyperSeq_eq_iff]
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [seqFiniteDeriv_def]
  simp only [sub_self]
  rfl

private lemma inv_abs_rm_ne_nat_of_ne_one {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ)
    {n : ℕ+} (hn : n ≠ 1) (k : ℕ) : 1 / |rm γ hγ n| ≠ (k : ℝ) := by
  intro hk
  have hrm_ne : rm γ hγ n ≠ 0 := rm_ne_zero hγ hirr n
  have hrm_abs_ne : |rm γ hγ n| ≠ 0 := abs_ne_zero.mpr hrm_ne
  have hk_pos : 0 < k := by
    by_contra hk0
    simp only [not_lt, nonpos_iff_eq_zero] at hk0
    subst hk0
    have hpos : 0 < 1 / |rm γ hγ n| := by positivity
    linarith
  have hk' : (k : ℝ) * |rm γ hγ n| = 1 := by
    rw [← hk, one_div_mul_cancel hrm_abs_ne]
  obtain ⟨m, hm⟩ := exists_int_sub_eq_rm hγ n
  rcases lt_trichotomy (rm γ hγ n) 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg] at hk'
    have hkm_eq : (k : ℝ) * ((m : ℝ) * γ - (n : ℝ)) = 1 := by
      have hsub : (m : ℝ) * γ - (n : ℝ) = -rm γ hγ n := by linarith
      rw [hsub, hk']
    have hzero' : (((k : ℤ) * m : ℤ) : ℝ) * γ + ((-((k : ℤ) * (n : ℤ)) - 1 : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination hkm_eq
    obtain ⟨hkm, hkn⟩ := int_mul_irrational_add_int_eq_zero hirr ((k : ℤ) * m)
      (-((k : ℤ) * (n : ℤ)) - 1) hzero'
    have hk_ne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk_pos.ne'
    have hm0 : m = 0 := (mul_eq_zero.mp hkm).resolve_left hk_ne
    have hkn1 : (k : ℤ) * (n : ℤ) = -1 := by omega
    nlinarith [n.pos]
  · exact hrm_ne hzero
  · rw [abs_of_pos hpos] at hk'
    have hkm_eq : (k : ℝ) * ((n : ℝ) - (m : ℝ) * γ) = 1 := by
      rw [hm, hk']
    have hzero' : (((k : ℤ) * m : ℤ) : ℝ) * γ + ((1 - (k : ℤ) * (n : ℤ) : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination -hkm_eq
    obtain ⟨hkm, hkn⟩ := int_mul_irrational_add_int_eq_zero hirr ((k : ℤ) * m)
      (1 - (k : ℤ) * (n : ℤ)) hzero'
    have hkn1 : (k : ℤ) * (n : ℤ) = 1 := by omega
    have hn1 : (n : ℕ) = 1 := by nlinarith [n.pos]
    exact hn (PNat.eq hn1)

private lemma rm_sqrt_two_one_abs_gt :
    let γ : ℝ := Real.sqrt 2
    let hγ : 0 < γ := Real.sqrt_pos.mpr (by norm_num)
    γ / 4 < |rm γ hγ 1| := by
  intro γ hγ
  have hsq : γ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ_pos : 0 < γ := hγ
  have hγ_gt : (1 : ℝ) < γ := by nlinarith
  have hγ_lt : γ < 3 / 2 := by nlinarith
  have hrm1 : rm γ hγ 1 = 1 - γ := by
    rw [rm_eq_iff hγ irrational_sqrt_two]
    refine ⟨⟨by linarith, by linarith⟩, 1, by simp⟩
  rw [hrm1, abs_of_neg (by linarith), neg_sub]
  nlinarith

/-- There exists `f : ℕ+ → ℝ` such that `Δ [f] = 0` while `f` is not `q`-a.e. constant. -/
theorem exists_hyperFiniteDeriv_eq_zero_not_isQAeConst {q : Ultrafilter ℕ+}
    (hq : IsIdempotentPNat q) :
    ∃ f : ℕ+ → ℝ, hyperFiniteDeriv hq (ofPNatFun q f) = 0 ∧ ¬ IsQAeConst q f := by
  let γ : ℝ := Real.sqrt 2
  have hγ : 0 < γ := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational γ := irrational_sqrt_two
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else (Nat.floor (1 / |x|) : ℝ)
  let f : ℕ+ → ℝ := fun n ↦ g (rm γ hγ n)
  refine ⟨f, ?_, ?_⟩
  · rw [hyperFiniteDeriv_eq_zero_iff]
    let S : Set ℕ+ := {n : ℕ+ | |rm γ hγ n| < γ / 4}
    have hS : S ∈ q := mem_abs_rm_lt_of_idempotent hq hγ hirr (by positivity)
    filter_upwards [hS] with n hnS
    have hn1 : n ≠ 1 := by
      rintro rfl
      exact rm_sqrt_two_one_abs_gt.not_ge hnS.le
    set x₀ : ℝ := rm γ hγ n
    have hx₀_ne : x₀ ≠ 0 := rm_ne_zero hγ hirr n
    let φ : ℝ → ℝ := fun y ↦ 1 / |y|
    have hφ_cont : ContinuousAt φ x₀ :=
      continuousAt_const.div continuousAt_id.abs (abs_ne_zero.mpr hx₀_ne)
    let k : ℕ := Nat.floor (φ x₀)
    have hk_le : (k : ℝ) ≤ φ x₀ := Nat.floor_le (by positivity)
    have hk_lt : φ x₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one (φ x₀)
    have hk_ne : φ x₀ ≠ (k : ℝ) := inv_abs_rm_ne_nat_of_ne_one hγ hirr hn1 k
    have hmem_Ioo : φ x₀ ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) :=
      ⟨lt_of_le_of_ne hk_le hk_ne.symm, hk_lt⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hφ_cont (isOpen_Ioo.mem_nhds hmem_Ioo))
    have hg_loc : ∀ y : ℝ, |y - x₀| < δ → g y = g x₀ := by
      intro y hy
      have hy_Ioo : φ y ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) :=
        hball (by simpa [Real.dist_eq] using hy)
      have hy_ne : y ≠ 0 := by
        rintro rfl
        have h0 : φ 0 = 0 := by simp [φ]
        rw [h0] at hy_Ioo
        linarith [Nat.cast_nonneg (α := ℝ) k, hy_Ioo.1]
      have hfloor_y : Nat.floor (φ y) = k :=
        (Nat.floor_eq_iff (by positivity)).mpr ⟨hy_Ioo.1.le, hy_Ioo.2⟩
      simp only [g, hy_ne, ↓reduceIte, hx₀_ne, φ, hfloor_y, k]
    let T : Set ℕ+ := {m : ℕ+ | |rm γ hγ m| < min δ (γ / 4)}
    have hT : T ∈ q := mem_abs_rm_lt_of_idempotent hq hγ hirr (lt_min hδ (by positivity))
    rw [← ofPNatFun_const q (f n), ofPNatFun_eq_iff]
    filter_upwards [hT] with m hmT
    have hm_δ : |rm γ hγ m| < δ := lt_of_lt_of_le hmT (min_le_left _ _)
    have hm_γ : |rm γ hγ m| < γ / 4 := lt_of_lt_of_le hmT (min_le_right _ _)
    have hadd : rm γ hγ (n + m) = x₀ + rm γ hγ m := rm_add_of_abs_lt hγ hirr hnS hm_γ
    have hdiff : |rm γ hγ (n + m) - x₀| < δ := by
      simpa [hadd] using hm_δ
    exact hg_loc (rm γ hγ (n + m)) hdiff
  · rintro ⟨r, hr⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max r 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hT : {n : ℕ+ | |rm γ hγ n| < 1 / ((N : ℝ) + 1)} ∈ q :=
      mem_abs_rm_lt_of_idempotent hq hγ hirr (one_div_pos.mpr hN_pos)
    obtain ⟨n, hfn, hn_lt⟩ := q.nonempty_of_mem (Filter.inter_mem hr hT)
    have hrm_ne : rm γ hγ n ≠ 0 := rm_ne_zero hγ hirr n
    have hrm_pos : 0 < |rm γ hγ n| := abs_pos.mpr hrm_ne
    have hdiv_gt : (N : ℝ) + 1 < 1 / |rm γ hγ n| :=
      (lt_one_div hN_pos hrm_pos).mpr hn_lt
    have hle_floor : N ≤ Nat.floor (1 / |rm γ hγ n|) :=
      Nat.le_floor (by linarith)
    have hfn_eq : f n = (Nat.floor (1 / |rm γ hγ n|) : ℝ) := by
      simp [f, g, hrm_ne]
    have hN_le_r : (N : ℝ) ≤ r := by
      calc
        (N : ℝ) ≤ (Nat.floor (1 / |rm γ hγ n|) : ℝ) := Nat.cast_le.mpr hle_floor
        _ = f n := hfn_eq.symm
        _ = r := hfn
    linarith [le_max_left r 1]

/-! ### Differentiating by `[rm_γ]` -/

/-- For irrational `γ > 0`, every `f : ℝ → ℝ` agrees on `ℕ+` with a `γ`-periodic function
`fHat : ℝ → ℝ`. -/
theorem exists_periodic_eqOn_pnat {γ : ℝ} (_hγ : 0 < γ) (hirr : Irrational γ) (f : ℝ → ℝ) :
    ∃ fHat : ℝ → ℝ, Function.Periodic fHat γ ∧ ∀ n : ℕ+, fHat n = f n := by
  classical
  let P : ℝ → Prop := fun x ↦ ∃ n : ℕ+, ∃ m : ℤ, x = (n : ℝ) + m * γ
  let fHat : ℝ → ℝ := fun x ↦ if h : P x then f h.choose else 0
  have huniq : ∀ {n₁ n₂ : ℕ+} {m₁ m₂ : ℤ},
      (n₁ : ℝ) + m₁ * γ = (n₂ : ℝ) + m₂ * γ → n₁ = n₂ := by
    intro n₁ n₂ m₁ m₂ heq
    have hzero : ((m₁ - m₂ : ℤ) : ℝ) * γ + (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    obtain ⟨_, hn_eq⟩ := int_mul_irrational_add_int_eq_zero hirr (m₁ - m₂)
      ((n₁ : ℤ) - (n₂ : ℤ)) hzero
    exact PNat.eq (by omega)
  refine ⟨fHat, fun x ↦ ?_, fun n ↦ ?_⟩
  · dsimp only [fHat]
    split_ifs with h₁ h₂ h₂
    · obtain ⟨m₁, hm₁⟩ := h₁.choose_spec
      obtain ⟨m₂, hm₂⟩ := h₂.choose_spec
      exact congrArg (fun k : ℕ+ ↦ f k)
        (huniq (n₁ := h₁.choose) (n₂ := h₂.choose) (m₁ := m₁) (m₂ := m₂ + 1)
          (by push_cast; linarith))
    · exfalso
      obtain ⟨n, m, hnm⟩ := h₁
      exact h₂ ⟨n, m - 1, by push_cast; linarith⟩
    · exfalso
      obtain ⟨n, m, hnm⟩ := h₂
      exact h₁ ⟨n, m + 1, by push_cast; linarith⟩
    · rfl
  · dsimp only [fHat]
    split_ifs with hnP
    · obtain ⟨m, hm⟩ := hnP.choose_spec
      exact congrArg (fun k : ℕ+ ↦ f k)
        (huniq (n₁ := hnP.choose) (n₂ := n) (m₁ := m) (m₂ := 0) (by simpa using hm.symm))
    · exact False.elim (hnP ⟨n, 0, by simp⟩)

/-- Predicate expressing that `D_γ f(n) = st(Δ f(n) / [rm_γ])` is defined (i.e. the quotient is
finite in `PNatHyperreal q`). -/
@[expose]
def HasDGammaDeriv (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ) (f : ℕ+ → ℝ) (n : ℕ+) : Prop :=
  Filter.Germ.IsFinite (seqFiniteDeriv q f n / ofPNatFun q (rm γ hγ))

/-- Definitional unfolding of `HasDGammaDeriv`. -/
theorem hasDGammaDeriv_def (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ) (f : ℕ+ → ℝ) (n : ℕ+) :
    HasDGammaDeriv q hγ f n ↔
      Filter.Germ.IsFinite (seqFiniteDeriv q f n / ofPNatFun q (rm γ hγ)) :=
  Iff.rfl

/-- The sequence derivative `D_γ f(n) = st(Δ f(n) / [rm_γ])` for `f : ℕ+ → ℝ` and `n : ℕ+`. -/
noncomputable def dGammaDeriv (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ) (f : ℕ+ → ℝ) (n : ℕ+) :
    ℝ :=
  Filter.Germ.stdPart (seqFiniteDeriv q f n / ofPNatFun q (rm γ hγ))

/-- Definitional unfolding of `dGammaDeriv`. -/
theorem dGammaDeriv_def (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ) (f : ℕ+ → ℝ) (n : ℕ+) :
    dGammaDeriv q hγ f n = Filter.Germ.stdPart (seqFiniteDeriv q f n / ofPNatFun q (rm γ hγ)) := by
  rfl

/-- Domain predicate for `D_γ` on `PNatHyperreal q`: `x` has a representative `f : ℕ+ → ℝ`
such that `HasDGammaDeriv q hγ f n` holds `q`-a.e. -/
@[expose]
def HasHyperDGammaDeriv (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ) (x : PNatHyperreal q) : Prop :=
  ∃ f : ℕ+ → ℝ, ofPNatFun q f = x ∧ {n : ℕ+ | HasDGammaDeriv q hγ f n} ∈ q

/-- Definitional unfolding of `HasHyperDGammaDeriv`. -/
theorem hasHyperDGammaDeriv_def (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ)
    (x : PNatHyperreal q) :
    HasHyperDGammaDeriv q hγ x ↔
      ∃ f : ℕ+ → ℝ, ofPNatFun q f = x ∧ {n : ℕ+ | HasDGammaDeriv q hγ f n} ∈ q :=
  Iff.rfl

/-- The hyperreal derivative operator `D_γ [f] = [n ↦ D_γ f(n)]` on `PNatHyperreal q`. -/
noncomputable def hyperDGammaDeriv (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ)
    (x : PNatHyperreal q) : PNatHyperreal q :=
  by
    classical
    exact if h : HasHyperDGammaDeriv q hγ x then
      ofPNatFun q (dGammaDeriv q hγ h.choose)
    else 0

/-- Definitional unfolding of `hyperDGammaDeriv`. -/
theorem hyperDGammaDeriv_def (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ)
    (x : PNatHyperreal q) :
    hyperDGammaDeriv q hγ x =
      by
        classical
        exact if h : HasHyperDGammaDeriv q hγ x then
          ofPNatFun q (dGammaDeriv q hγ h.choose)
        else 0 := by
  rfl

/-- Domain membership of `ofPNatFun q f` for `hyperDGammaDeriv` is independent of the choice of
representative when `q` is idempotent. -/
theorem hasHyperDGammaDeriv_ofPNatFun_iff {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (f : ℕ+ → ℝ) :
    HasHyperDGammaDeriv q hγ (ofPNatFun q f) ↔ {n : ℕ+ | HasDGammaDeriv q hγ f n} ∈ q := by
  constructor
  · rintro ⟨g, hgf, hg_dom⟩
    have hseq := (ofHyperSeq_eq_iff q _ _).mp
      (iterated_seqFiniteDeriv_eq_of_germ_eq hq hgf)
    filter_upwards [hg_dom, hseq] with n hgn hseq_n
    rw [hasDGammaDeriv_def, ← hseq_n]
    exact hgn
  · intro hf
    exact ⟨f, rfl, hf⟩

/-- Well-defined evaluation of `hyperDGammaDeriv q hγ` on `[f]` when `q` is idempotent. -/
theorem hyperDGammaDeriv_ofPNatFun {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) {f : ℕ+ → ℝ} (hf : {n : ℕ+ | HasDGammaDeriv q hγ f n} ∈ q) :
    hyperDGammaDeriv q hγ (ofPNatFun q f) = ofPNatFun q (dGammaDeriv q hγ f) := by
  classical
  rw [hyperDGammaDeriv_def]
  split_ifs with hdom
  · rw [ofPNatFun_eq_iff]
    have hseq := (ofHyperSeq_eq_iff q _ _).mp
      (iterated_seqFiniteDeriv_eq_of_germ_eq hq hdom.choose_spec.1)
    filter_upwards [hseq] with n hn
    rw [dGammaDeriv_def, dGammaDeriv_def, hn]
  · exact False.elim (hdom ((hasHyperDGammaDeriv_ofPNatFun_iff hq hγ f).mpr hf))

private lemma periodic_toIcoMod_comp {γ : ℝ} (hγ : 0 < γ) (f : ℝ → ℝ) :
    Function.Periodic (fun x : ℝ ↦ f (toIcoMod hγ (-γ / 2) x)) γ := by
  intro x
  have hmod : toIcoMod hγ (-γ / 2) (x + γ) = toIcoMod hγ (-γ / 2) x := by
    convert toIcoMod_add_zsmul hγ (-γ / 2) x 1
    simp
  change f (toIcoMod hγ (-γ / 2) (x + γ)) = f (toIcoMod hγ (-γ / 2) x)
  rw [hmod]

private lemma hasDerivAt_comp_toIcoMod_pnat {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioo (-γ / 2) (γ / 2))) (n : ℕ+) :
    HasDerivAt (fun x : ℝ ↦ f (toIcoMod hγ (-γ / 2) x)) (deriv f (rm γ hγ n)) (n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_int_sub_eq_rm hγ n
  have hmem : rm γ hγ n ∈ Set.Ioo (-γ / 2) (γ / 2) := rm_mem_Ioo hγ hirr n
  have hdiff_rm : DifferentiableAt ℝ f (rm γ hγ n) :=
    hf.differentiableAt (isOpen_Ioo.mem_nhds hmem)
  have hsub_deriv : HasDerivAt (fun x : ℝ ↦ f (x - (k : ℝ) * γ))
      (deriv f (rm γ hγ n)) (n : ℝ) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ) * γ) 1 (n : ℝ) :=
      (hasDerivAt_id (n : ℝ)).sub_const ((k : ℝ) * γ)
    have hdiff_rm' : HasDerivAt f (deriv f (rm γ hγ n)) ((n : ℝ) - (k : ℝ) * γ) := by
      rw [hk]
      exact hdiff_rm.hasDerivAt
    have hcomp := hdiff_rm'.comp (n : ℝ) hlin
    simpa [Function.comp_def] using hcomp
  refine hsub_deriv.congr_of_eventuallyEq ?_
  let δ : ℝ := min (rm γ hγ n - (-γ / 2)) (γ / 2 - rm γ hγ n)
  have hδ : 0 < δ := lt_min (by linarith [hmem.1]) (by linarith [hmem.2])
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  have hy_sub_mem : y - (k : ℝ) * γ ∈ Set.Ico (-γ / 2) (-γ / 2 + γ) := by
    refine ⟨?_, ?_⟩
    · linarith [hy.1, min_le_left (rm γ hγ n - (-γ / 2)) (γ / 2 - rm γ hγ n)]
    · linarith [hy.2, min_le_right (rm γ hγ n - (-γ / 2)) (γ / 2 - rm γ hγ n)]
  have hmod : toIcoMod hγ (-γ / 2) y = y - (k : ℝ) * γ := by
    rw [toIcoMod_eq_iff]
    refine ⟨hy_sub_mem, k, ?_⟩
    rw [zsmul_eq_mul]
    ring
  change f (toIcoMod hγ (-γ / 2) y) = f (y - (k : ℝ) * γ)
  rw [hmod]

/-- If `f` is differentiable on `(-γ / 2, γ / 2)`, then `[f ∘ rm_γ]` lies in the domain of
`hyperDGammaDeriv q hγ`. -/
theorem hasHyperDGammaDeriv_comp_rm {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioo (-γ / 2) (γ / 2))) :
    HasHyperDGammaDeriv q hγ (ofPNatFun q (fun n : ℕ+ ↦ f (rm γ hγ n))) := by
  rw [hasHyperDGammaDeriv_ofPNatFun_iff hq hγ]
  let fHat : ℝ → ℝ := fun x ↦ f (toIcoMod hγ (-γ / 2) x)
  have hfper : Function.Periodic fHat γ := periodic_toIcoMod_comp hγ f
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hdiff : DifferentiableAt ℝ fHat (n : ℝ) :=
    (hasDerivAt_comp_toIcoMod_pnat hγ hirr hf n).differentiableAt
  have hfin := (stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hfper hdiff).1
  have hseq_eq : seqFiniteDeriv q (fun k : ℕ+ ↦ f (rm γ hγ k)) n = finiteDeriv q fHat (n : ℝ) := by
    rw [seqFiniteDeriv_def, finiteDeriv_eq_ofPNatFun]
    congr 1
    ext m
    simp [fHat, rm_def]
  rw [hasDGammaDeriv_def, hseq_eq]
  exact hfin

/-- Chain rule for `D_γ`: if `f` is differentiable on `(-γ / 2, γ / 2)`, then
`D_γ [f ∘ rm_γ] = [f' ∘ rm_γ]`. -/
theorem hyperDGammaDeriv_comp_rm {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioo (-γ / 2) (γ / 2))) :
    hyperDGammaDeriv q hγ (ofPNatFun q (fun n : ℕ+ ↦ f (rm γ hγ n))) =
      ofPNatFun q (fun n : ℕ+ ↦ deriv f (rm γ hγ n)) := by
  have hdom := hasHyperDGammaDeriv_comp_rm hq hγ hirr hf
  have hmem := (hasHyperDGammaDeriv_ofPNatFun_iff hq hγ _).mp hdom
  rw [hyperDGammaDeriv_ofPNatFun hq hγ hmem, ofPNatFun_eq_iff]
  let fHat : ℝ → ℝ := fun x ↦ f (toIcoMod hγ (-γ / 2) x)
  have hfper : Function.Periodic fHat γ := periodic_toIcoMod_comp hγ f
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hderiv_at := hasDerivAt_comp_toIcoMod_pnat hγ hirr hf n
  have hstd := (stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hfper hderiv_at.differentiableAt).2
  have hseq_eq : seqFiniteDeriv q (fun k : ℕ+ ↦ f (rm γ hγ k)) n = finiteDeriv q fHat (n : ℝ) := by
    rw [seqFiniteDeriv_def, finiteDeriv_eq_ofPNatFun]
    congr 1
    ext m
    simp [fHat, rm_def]
  rw [dGammaDeriv_def, hseq_eq, hstd, hderiv_at.deriv]

/-- Example of differentiating by `[rm_γ]`:
`D_γ(exp [rm_γ] + [rm_γ]^3 + cos(2 [rm_γ])) = exp [rm_γ] + 3 [rm_γ]^2 - 2 sin(2 [rm_γ])`. -/
theorem hyperDGammaDeriv_example {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) :
    hyperDGammaDeriv q hγ
        (pnatNonstandardExt q Real.exp (ofPNatFun q (rm γ hγ)) +
          (ofPNatFun q (rm γ hγ)) ^ 3 +
          pnatNonstandardExt q Real.cos (2 * ofPNatFun q (rm γ hγ))) =
      pnatNonstandardExt q Real.exp (ofPNatFun q (rm γ hγ)) +
        3 * (ofPNatFun q (rm γ hγ)) ^ 2 -
        2 * pnatNonstandardExt q Real.sin (2 * ofPNatFun q (rm γ hγ)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x + x ^ 3 + Real.cos (2 * x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (Real.exp x + 3 * x ^ 2 - 2 * Real.sin (2 * x)) x := by
    intro x
    have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * 2) x :=
      (Real.hasDerivAt_cos (2 * x)).comp x (by simpa using (hasDerivAt_id x).const_mul 2)
    convert (h1.add h2).add h3 using 1
    ring
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo (-γ / 2) (γ / 2)) :=
    fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
  have h2_eq : (2 : PNatHyperreal q) = ofPNatFun q (fun _ ↦ 2) := rfl
  have h3_eq : (3 : PNatHyperreal q) = ofPNatFun q (fun _ ↦ 3) := rfl
  have hlhs :
      pnatNonstandardExt q Real.exp (ofPNatFun q (rm γ hγ)) +
        (ofPNatFun q (rm γ hγ)) ^ 3 +
        pnatNonstandardExt q Real.cos (2 * ofPNatFun q (rm γ hγ)) =
        ofPNatFun q (fun n : ℕ+ ↦ f (rm γ hγ n)) := by
    rw [pnatNonstandardExt_ofPNatFun, ← ofPNatFun_pow, h2_eq, ← ofPNatFun_mul,
      pnatNonstandardExt_ofPNatFun, ← ofPNatFun_add, ← ofPNatFun_add]
    rfl
  have hrhs :
      pnatNonstandardExt q Real.exp (ofPNatFun q (rm γ hγ)) +
        3 * (ofPNatFun q (rm γ hγ)) ^ 2 -
        2 * pnatNonstandardExt q Real.sin (2 * ofPNatFun q (rm γ hγ)) =
        ofPNatFun q (fun n : ℕ+ ↦ deriv f (rm γ hγ n)) := by
    rw [pnatNonstandardExt_ofPNatFun, ← ofPNatFun_pow, h3_eq, ← ofPNatFun_mul,
      h2_eq, ← ofPNatFun_mul, pnatNonstandardExt_ofPNatFun, ← ofPNatFun_mul,
      ← ofPNatFun_add, ← ofPNatFun_sub]
    congr 1
    ext n
    exact (hderiv (rm γ hγ n)).deriv.symm
  rw [hlhs, hrhs]
  exact hyperDGammaDeriv_comp_rm hq hγ hirr hf_diff

end Papers.arxiv_2411_14689

end
