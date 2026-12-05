module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ThresholdCore
public import Papers.arxiv_2409_02660.Peierls
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Mean-Field Propagation of Chaos, Upper Domains of Attraction, and Coupled Asymptotics

Formalizes the cellular-automaton propagation-of-chaos, all-time column-independence, upper domain
of attraction, optimal minimax `[0, 1]` payout uniqueness, and convergence-in-probability results
from §§1.3, 1.4, and 2.7 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660v1`, `2024-09-04`), under
standard Lean axioms.

## Main declarations & source correspondence (`namespace Papers.arxiv_2409_02660`)

- `probABStep`, `probABStep_two_mul`, `map_caAB_bernoulliHomMeasure`, `caAB_iIndepFun_and_hasLaw`,
  `map_caAB_two_mul_pearlCrit`, `caAb_cols_iIndepFun_all_time`, `caAbHat_cols_iIndepFun_all_time`
  (`minmax.tex` §1.3 L596–603 `\eqref{column}`, §1.4 L679, §2.7 L1362).
- `colMap{A,b,F,FHat}_dirac{Zero,One}`, `domainOne`, `domainHatOne`, `prodCol_mem_domainOne_of_gt`,
  `mem_domain{One,HatOne}_iff_meanCol_tendsto_one` (`minmax.tex` §2.7 L1417–1425).
- `GameGraph.exists_boundary_eq_sup_inf`, `GameGraph.existsUnique_boundary_eq_sup_inf_of_injective`,
  `GameGraph.ae_existsUnique_boundary_eq_sup_inf` (`minmax.tex` §1.3 L659–663 eq. (1.23)).
- `caU{Ab,aB}_shift`, `map_caU{Ab,aB}_uniformIccProdMeasure`, `tendsto_caU{Ab,aB}_measureReal_zero`,
  `tendstoInMeasure_caU{Ab_critAb,aB_critaB}`, `caUAbCaptionSwap`,
  `exists_caUAbCaptionSwap_prob_ne_probAb` (`minmax.tex` L653 `\label{fig:Ucell}`, witnessing the
  Figure 5 caption min/max swap via $7/16 \ne 9/16$ at $n = 1$, $p = 1/2$).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

private lemma infinitePi_map_pair {ι κ α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {idx : ι × Fin 2 → κ} (hInj : Function.Injective idx)
    {op : α × α → α} (hOp : Measurable op) :
    (Measure.infinitePi fun _ : κ ↦ μ).map (fun x i ↦ op (x (idx (i, 0)), x (idx (i, 1)))) =
      Measure.infinitePi fun _ : ι ↦ (μ.prod μ).map op := by
  let pull : (κ → α) → (ι × Fin 2 → α) := fun x p ↦ x (idx p)
  let curry := MeasurableEquiv.curry ι (Fin 2) α
  let g : (Fin 2 → α) → α := fun u ↦ op (u 0, u 1)
  have hPull : Measurable pull := Measurable.of_eval fun p ↦ measurable_pi_apply (idx p)
  have hg : Measurable g := hOp.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hEv : Measurable fun (w : ι → Fin 2 → α) i ↦ g (w i) :=
    Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply i)
  rw [show (fun x i ↦ op (x (idx (i, 0)), x (idx (i, 1)))) = (fun w i ↦ g (w i)) ∘ (curry ∘ pull)
      from rfl, ← Measure.map_map hEv (curry.measurable.comp hPull),
    ← Measure.map_map curry.measurable hPull, Measure.map_infinitePi_infinitePi_of_inj hInj,
    Measure.infinitePi_map_curry (fun (_ : ι) (_ : Fin 2) ↦ μ),
    Measure.infinitePi_map_pi _ (fun _ ↦ hg)]
  refine congrArg Measure.infinitePi (funext fun _ ↦ ?_)
  have hI := (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 2 ↦ μ)).indepFun
    (show (0 : Fin 2) ≠ 1 by decide)
  rw [show g = op ∘ fun u : Fin 2 → α ↦ (u 0, u 1) from rfl,
    ← Measure.map_map hOp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)),
    hI.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-! ### Mean-Field Propagation of Chaos for $X^{{\rm AB}, p}_t$ (`minmax.tex` L596–598, L679) -/

/-- Single-site intensity of `caAB t` started from homogeneous Bernoulli product measure. -/
def probABStep : ℕ → unitInterval → unitInterval
  | 0, p => p
  | t + 1, p =>
    let q := probABStep t p
    if (t + 1) % 2 = 0 then ⟨(q : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ q.2.1 q.2.2⟩
    else ⟨1 - (1 - (q : ℝ)) ^ 2, by nlinarith [q.2.1, q.2.2],
      by nlinarith [sq_nonneg (1 - (q : ℝ))]⟩
/-- Structural recursion equation for `probABStep`. -/
theorem probABStep_def (t : ℕ) (p : unitInterval) :
    probABStep t p = match t with
      | 0 => p
      | k + 1 =>
        let q := probABStep k p
        if (k + 1) % 2 = 0 then ⟨(q : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ q.2.1 q.2.2⟩
        else ⟨1 - (1 - (q : ℝ)) ^ 2, by nlinarith [q.2.1, q.2.2],
          by nlinarith [sq_nonneg (1 - (q : ℝ))]⟩ := by cases t <;> rfl
/-- Initial value of `probABStep` at time `0`. -/
@[simp] theorem probABStep_zero (p : unitInterval) : probABStep 0 p = p := by rfl
/-- Even-time step recursion for `probABStep`. -/
theorem probABStep_succ_even (t : ℕ) (ht : (t + 1) % 2 = 0) (p : unitInterval) :
    (probABStep (t + 1) p : ℝ) = (probABStep t p : ℝ) ^ 2 := by simp [probABStep, ht]
/-- Odd-time step recursion for `probABStep`. -/
theorem probABStep_succ_odd (t : ℕ) (ht : (t + 1) % 2 ≠ 0) (p : unitInterval) :
    (probABStep (t + 1) p : ℝ) = 1 - (1 - (probABStep t p : ℝ)) ^ 2 := by simp [probABStep, ht]
/-- At even times `2 * n`, `probABStep (2 * n) p` equals `probAB n p`. -/
theorem probABStep_two_mul (n : ℕ) (p : unitInterval) :
    (probABStep (2 * n) p : ℝ) = probAB n (p : ℝ) := by
  induction n with
  | zero => simp [probAB_zero]
  | succ k ih => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      probABStep_succ_even _ (by omega), probABStep_succ_odd _ (by omega), ih, probAB_succ]

private lemma map_stepA_bernoulliHomMeasure (p : unitInterval) :
    (bernoulliHomMeasure (ℕ × ℕ) p).map stepA =
      bernoulliHomMeasure (ℕ × ℕ) ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ p.2.1 p.2.2⟩ := by
  have hInj : Function.Injective (fun s : (ℕ × ℕ) × Fin 2 ↦ (2 * s.1.1 + s.2.1, s.1.2)) :=
    fun ⟨⟨i₁, j₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨i₂, j₂⟩, ⟨b₂, hb₂⟩⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext (by dsimp; omega) h.2) (Fin.ext (by dsimp; omega))
  let q : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ p.2.1 p.2.2⟩
  let op : Bool × Bool → Bool := fun z ↦ z.1 && z.2
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_def, show stepA = fun x r ↦ op (x (2 * r.1 + (0 : Fin 2).1, r.2),
      x (2 * r.1 + (1 : Fin 2).1, r.2)) by ext x ⟨i, j⟩; simp [stepA_def, op],
    infinitePi_map_pair _ hInj (measurable_of_finite op)]
  refine congrArg Measure.infinitePi (funext fun _ ↦ ?_)
  have : IsProbabilityMeasure (((bernoulliMeasure true false p).prod
      (bernoulliMeasure true false p)).map op) :=
    ⟨by rw [Measure.map_apply (measurable_of_finite op) .univ, Set.preimage_univ, measure_univ]⟩
  have hB (r : unitInterval) : (bernoulliMeasure true false r) {true} = unitInterval.toNNReal r :=
    by rw [← map_eval_bernoulliProdMeasure (fun _ : Unit ↦ r) (),
      Measure.map_apply (measurable_pi_apply ()) (measurableSet_singleton _)]
       exact bernoulliProdMeasure_eval_true (fun _ : Unit ↦ r) ()
  have hT : (((bernoulliMeasure true false p).prod (bernoulliMeasure true false p)).map op) {true} =
      (bernoulliMeasure true false q) {true} := by
    rw [Measure.map_apply (measurable_of_finite op) (measurableSet_singleton _),
      show op ⁻¹' {true} = ({true} : Set Bool) ×ˢ {true} by ext ⟨_ | _, _ | _⟩ <;> simp [op],
      Measure.prod_prod, hB p, hB q, ← ENNReal.coe_mul]
    exact congrArg ENNReal.ofNNReal (Subtype.ext (by simp [q, sq]))
  exact Measure.ext_of_singleton fun b ↦ by
    cases b
    · rw [show ({false} : Set Bool) = {true}ᶜ by ext (_ | _) <;> simp,
        prob_compl_eq_one_sub (measurableSet_singleton _),
        prob_compl_eq_one_sub (measurableSet_singleton _), hT]
    · exact hT

/-- Started from homogeneous Bernoulli product measure of intensity `p`, `caAB t` has homogeneous
Bernoulli product law of intensity `probABStep t p` at every time `t`. -/
theorem map_caAB_bernoulliHomMeasure (t : ℕ) (p : unitInterval) :
    (bernoulliHomMeasure (ℕ × ℕ) p).map (caAB t) =
      bernoulliHomMeasure (ℕ × ℕ) (probABStep t p) := by
  induction t with
  | zero => rw [show caAB 0 = id from rfl, probABStep_zero, Measure.map_id]
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 0
    · rw [show caAB (k + 1) = stepA ∘ caAB k from funext (caEvol_succ_even stepA stepB k hk),
        ← Measure.map_map measurable_stepA (measurable_caAB k), ih, map_stepA_bernoulliHomMeasure]
      simp [probABStep, hk]
    · let dual : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := flipConfig ∘ fun x r ↦ x (r.2, r.1)
      have hMD : Measurable dual :=
        measurable_flipConfig.comp (Measurable.of_eval fun r ↦ measurable_pi_apply (r.2, r.1))
      have hMapD (r : unitInterval) : (bernoulliHomMeasure (ℕ × ℕ) r).map dual =
          bernoulliHomMeasure (ℕ × ℕ) (unitInterval.symm r) := by
        rw [← Measure.map_map measurable_flipConfig
            (Measurable.of_eval fun q ↦ measurable_pi_apply (q.2, q.1)),
          show (bernoulliHomMeasure (ℕ × ℕ) r).map (fun x q ↦ x (q.2, q.1)) =
            bernoulliHomMeasure (ℕ × ℕ) r by
            rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
            exact Measure.map_infinitePi_infinitePi_of_inj (Equiv.prodComm ℕ ℕ).injective,
          map_flipConfig_bernoulliHomMeasure]
      rw [show caAB (k + 1) = (dual ∘ stepA ∘ dual) ∘ caAB k by
          ext x ⟨i, j⟩; rw [Function.comp_apply, caAB_def, caEvol_succ_odd _ _ k hk, ← caAB_def]
          simp [dual, stepB_def, stepA_def, flipConfig_apply],
        ← Measure.map_map (hMD.comp (measurable_stepA.comp hMD)) (measurable_caAB k), ih,
        ← Measure.map_map hMD (measurable_stepA.comp hMD), ← Measure.map_map measurable_stepA hMD,
        hMapD, map_stepA_bernoulliHomMeasure, hMapD]
      exact congrArg _ (Subtype.ext (by simp [probABStep, hk]))

/-- Under homogeneous Bernoulli product measure of intensity `p`, the coordinates of `caAB t` are
i.i.d. with common law `bernoulliMeasure true false (probABStep t p)` at every time `t`. -/
theorem caAB_iIndepFun_and_hasLaw (t : ℕ) (p : unitInterval) :
    iIndepFun (fun (q : ℕ × ℕ) (x : ℕ × ℕ → Bool) ↦ caAB t x q)
        (bernoulliHomMeasure (ℕ × ℕ) p) ∧
      ∀ q : ℕ × ℕ, HasLaw (fun x : ℕ × ℕ → Bool ↦ caAB t x q)
        (bernoulliMeasure true false (probABStep t p)) (bernoulliHomMeasure (ℕ × ℕ) p) := by
  have hMeas : ∀ q, Measurable (fun x : ℕ × ℕ → Bool ↦ caAB t x q) := fun q ↦
    (measurable_pi_apply q).comp (measurable_caAB t)
  have hLaw : ∀ q, HasLaw (fun x : ℕ × ℕ → Bool ↦ caAB t x q)
      (bernoulliMeasure true false (probABStep t p)) (bernoulliHomMeasure (ℕ × ℕ) p) := fun q ↦
    ⟨(hMeas q).aemeasurable, by
      change (bernoulliHomMeasure (ℕ × ℕ) p).map ((fun y : ℕ × ℕ → Bool ↦ y q) ∘ caAB t) = _
      rw [← Measure.map_map (measurable_pi_apply q) (measurable_caAB t),
        map_caAB_bernoulliHomMeasure, bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure]⟩
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hMeas).mpr ?_, hLaw⟩
  rw [show (fun (x : ℕ × ℕ → Bool) (q : ℕ × ℕ) ↦ caAB t x q) = caAB t from rfl,
    map_caAB_bernoulliHomMeasure, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  exact congrArg Measure.infinitePi (funext fun q ↦ (hLaw q).map_eq.symm)

/-- The homogeneous Bernoulli product measure at critical intensity `pearlCrit` is invariant under
every two-step iterate `caAB (2 * n)`. -/
theorem map_caAB_two_mul_pearlCrit (n : ℕ) :
    (bernoulliHomMeasure (ℕ × ℕ) ⟨pearlCrit, pearlCrit_pos.le, pearlCrit_lt_one.le⟩).map
        (caAB (2 * n)) =
      bernoulliHomMeasure (ℕ × ℕ) ⟨pearlCrit, pearlCrit_pos.le, pearlCrit_lt_one.le⟩ := by
  let pCrit : unitInterval := ⟨pearlCrit, pearlCrit_pos.le, pearlCrit_lt_one.le⟩
  rw [map_caAB_bernoulliHomMeasure (2 * n) pCrit]
  exact congrArg _ (Subtype.ext ((probABStep_two_mul n pCrit).trans (probAB_eq_pearlCrit n)))

/-! ### All-Time Column Independence (`\eqref{column}`, `minmax.tex` L600–603, L1362) -/

section AllTimeColumns
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ : Ω → ℕ × ℕ → Bool} {μ : ProbabilityMeasure (ℕ → Bool)}

private lemma cols_odd_stepA {Y : ℕ → Ω → (ℕ → Bool)} {ν : ProbabilityMeasure (ℕ → Bool)}
    (hIndep : iIndepFun Y P) (hLaw : ∀ i : ℕ, HasLaw (Y i) (ν : Measure (ℕ → Bool)) P) :
    iIndepFun (fun i ω ↦ phiA (Y (2 * i) ω, Y (2 * i + 1) ω)) P ∧
      ∀ i : ℕ, HasLaw (fun ω ↦ phiA (Y (2 * i) ω, Y (2 * i + 1) ω))
        (colMapA ν : Measure (ℕ → Bool)) P := by
  have hMY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hLaw i).aemeasurable
  let Z : ℕ → Ω → (ℕ → Bool) := fun i ω ↦ phiA (Y (2 * i) ω, Y (2 * i + 1) ω)
  have hZM : ∀ i, AEMeasurable (Z i) P := fun i ↦
    measurable_phiA.comp_aemeasurable ((hMY (2 * i)).prodMk (hMY (2 * i + 1)))
  have hInj : Function.Injective (fun s : ℕ × Fin 2 ↦ 2 * s.1 + s.2.1) :=
    fun ⟨i₁, ⟨b₁, hb₁⟩⟩ ⟨i₂, ⟨b₂, hb₂⟩⟩ h ↦
      Prod.ext (by dsimp at h ⊢; omega) (Fin.ext (by dsimp at h ⊢; omega))
  let pairOp : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool) :=
    fun x i ↦ phiA (x (2 * i + (0 : Fin 2).1), x (2 * i + (1 : Fin 2).1))
  have hMP : Measurable pairOp := Measurable.of_eval fun i ↦ measurable_phiA.comp
    ((measurable_pi_apply (2 * i)).prodMk (measurable_pi_apply (2 * i + 1)))
  have hMap : P.map (fun ω i ↦ Z i ω) =
      Measure.infinitePi fun _ : ℕ ↦ (colMapA ν : Measure (ℕ → Bool)) := by
    rw [show (fun ω i ↦ Z i ω) = pairOp ∘ fun ω k ↦ Y k ω from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hMP.aemeasurable (aemeasurable_pi_iff.mpr hMY),
      hIndep.map_fun_eq_infinitePi_map₀' hMY,
      congrArg Measure.infinitePi (funext fun k ↦ (hLaw k).map_eq)]
    exact infinitePi_map_pair _ hInj measurable_phiA
  have hZLaw : ∀ i : ℕ, HasLaw (Z i) (colMapA ν : Measure (ℕ → Bool)) P := fun i ↦ ⟨hZM i, by
    rw [show Z i = (fun z : ℕ → ℕ → Bool ↦ z i) ∘ fun ω j ↦ Z j ω from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        (aemeasurable_pi_iff.mpr hZM), hMap, Measure.infinitePi_map_eval]⟩
  exact ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map₀' hZM).mpr
    (by simp_rw [(hZLaw _).map_eq]; exact hMap), hZLaw⟩

/-- Started from i.i.d. initial columns of common law `μ`, the columns of `caAb t` remain mutually
independent at every time `t`, with common law `colMapF^[t / 2] μ` when `t` is even and
`colMapb (colMapF^[t / 2] μ)` when `t` is odd. -/
theorem caAb_cols_iIndepFun_all_time (hIndep : iIndepFun (fun i ω j ↦ X₀ ω (i, j)) P)
    (hLaw : ∀ i : ℕ, HasLaw (fun ω j ↦ X₀ ω (i, j)) (μ : Measure (ℕ → Bool)) P) (t : ℕ) :
    iIndepFun (fun i ω j ↦ caAb t (X₀ ω) (i, j)) P ∧
      ∀ i : ℕ, HasLaw (fun ω j ↦ caAb t (X₀ ω) (i, j))
        ((if t % 2 = 0 then colMapF^[t / 2] μ else colMapb (colMapF^[t / 2] μ)) :
          Measure (ℕ → Bool)) P := by
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · simpa only [show (2 * n) % 2 = 0 by omega, ↓reduceIte, show (2 * n) / 2 = n by omega]
      using caAb_cols_iIndepFun_and_hasLaw hIndep hLaw n
  · have hOdd : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [hOdd, ↓reduceIte, show (2 * n + 1) / 2 = n by omega]
    obtain ⟨hI, hL⟩ := caAb_cols_iIndepFun_and_hasLaw hIndep hLaw n
    have hEq (i : ℕ) (ω : Ω) : (fun j ↦ caAb (2 * n + 1) (X₀ ω) (i, j)) =
        phib (fun j ↦ caAb (2 * n) (X₀ ω) (i, j)) := by
      ext j; rw [caAb_def, caEvol_succ_odd _ _ (2 * n) hOdd, stepb_def, phib_def, ← caAb_def]
    refine ⟨(hI.comp (fun _ ↦ phib) (fun _ ↦ measurable_phib)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (hEq i ω).symm, fun i ↦ ?_⟩
    rw [show (fun ω j ↦ caAb (2 * n + 1) (X₀ ω) (i, j)) =
        phib ∘ fun ω j ↦ caAb (2 * n) (X₀ ω) (i, j) from funext (hEq i)]
    exact ⟨measurable_phib.comp_aemeasurable (hL i).1, by
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_phib.aemeasurable (hL i).1,
        (hL i).map_eq]; rfl⟩

/-- Started from i.i.d. initial columns of common law `μ`, the columns of `caAbHat t` remain
mutually independent at every time `t`, with common law `colMapFHat^[t / 2] μ` when `t` is even
and `colMapA (colMapFHat^[t / 2] μ)` when `t` is odd. -/
theorem caAbHat_cols_iIndepFun_all_time (hIndep : iIndepFun (fun i ω j ↦ X₀ ω (i, j)) P)
    (hLaw : ∀ i : ℕ, HasLaw (fun ω j ↦ X₀ ω (i, j)) (μ : Measure (ℕ → Bool)) P) (t : ℕ) :
    iIndepFun (fun i ω j ↦ caAbHat t (X₀ ω) (i, j)) P ∧
      ∀ i : ℕ, HasLaw (fun ω j ↦ caAbHat t (X₀ ω) (i, j))
        ((if t % 2 = 0 then colMapFHat^[t / 2] μ else colMapA (colMapFHat^[t / 2] μ)) :
          Measure (ℕ → Bool)) P := by
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · simpa only [show (2 * n) % 2 = 0 by omega, ↓reduceIte, show (2 * n) / 2 = n by omega]
      using caAbHat_cols_iIndepFun_and_hasLaw hIndep hLaw n
  · have hOdd : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [hOdd, ↓reduceIte, show (2 * n + 1) / 2 = n by omega]
    obtain ⟨hIA, hLA⟩ := cols_odd_stepA (caAbHat_cols_iIndepFun_and_hasLaw hIndep hLaw n).1
      (caAbHat_cols_iIndepFun_and_hasLaw hIndep hLaw n).2
    have hEq (i : ℕ) (ω : Ω) : (fun j ↦ caAbHat (2 * n + 1) (X₀ ω) (i, j)) =
        phiA (fun j ↦ caAbHat (2 * n) (X₀ ω) (2 * i, j),
          fun j ↦ caAbHat (2 * n) (X₀ ω) (2 * i + 1, j)) := by
      ext j; rw [caAbHat_def, caEvol_succ_odd _ _ (2 * n) hOdd, stepA_def, phiA_def, ← caAbHat_def]
    exact ⟨hIA.congr fun i ↦ ae_of_all _ fun ω ↦ (hEq i ω).symm, fun i ↦ by
      rw [show (fun ω j ↦ caAbHat (2 * n + 1) (X₀ ω) (i, j)) = _ from funext (hEq i)]; exact hLA i⟩

end AllTimeColumns

/-! ### Fixed Points and Upper Domains of Attraction (`minmax.tex` L1417–1425) -/

private lemma colMap_dirac_const (b : Bool) :
    let d : ProbabilityMeasure (ℕ → Bool) := ⟨Measure.dirac (fun _ ↦ b), inferInstance⟩
    colMapA d = d ∧ colMapb d = d := by
  intro d; refine ⟨?_, ?_⟩ <;> rw [← ProbabilityMeasure.toMeasure_injective.eq_iff]
  · rw [colMapA_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.coe_mk, Measure.dirac_prod_dirac, Measure.map_dirac' measurable_phiA]
    exact congrArg Measure.dirac (funext fun _ ↦ Bool.and_self b)
  · rw [colMapb_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk,
      Measure.map_dirac' measurable_phib]
    exact congrArg Measure.dirac (funext fun _ ↦ Bool.or_self b)

/-- The all-false point mass `diracZero` is a fixed point of `colMapA`. -/
@[simp] theorem colMapA_diracZero : colMapA diracZero = diracZero := (colMap_dirac_const false).1
/-- The all-false point mass `diracZero` is a fixed point of `colMapb`. -/
@[simp] theorem colMapb_diracZero : colMapb diracZero = diracZero := (colMap_dirac_const false).2
/-- The all-false point mass `diracZero` is a fixed point of `colMapF`. -/
@[simp] theorem colMapF_diracZero : colMapF diracZero = diracZero := by
  rw [colMapF_def, colMapb_diracZero, colMapA_diracZero]
/-- The all-false point mass `diracZero` is a fixed point of `colMapFHat`. -/
@[simp] theorem colMapFHat_diracZero : colMapFHat diracZero = diracZero := by
  rw [colMapFHat_def, colMapA_diracZero, colMapb_diracZero]
/-- The all-true point mass `diracOne` is a fixed point of `colMapA`. -/
@[simp] theorem colMapA_diracOne : colMapA diracOne = diracOne := (colMap_dirac_const true).1
/-- The all-true point mass `diracOne` is a fixed point of `colMapb`. -/
@[simp] theorem colMapb_diracOne : colMapb diracOne = diracOne := (colMap_dirac_const true).2
/-- The all-true point mass `diracOne` is a fixed point of `colMapF`. -/
@[simp] theorem colMapF_diracOne : colMapF diracOne = diracOne := by
  rw [colMapF_def, colMapb_diracOne, colMapA_diracOne]
/-- The all-true point mass `diracOne` is a fixed point of `colMapFHat`. -/
@[simp] theorem colMapFHat_diracOne : colMapFHat diracOne = diracOne := by
  rw [colMapFHat_def, colMapA_diracOne, colMapb_diracOne]

/-- Upper domain of attraction of `diracOne` under `colMapF` in `stationaryMeasures`. -/
def domainOne : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapF^[n] μ) atTop (nhds diracOne)}
/-- Upper domain of attraction of `diracOne` under `colMapFHat` in `stationaryMeasures`. -/
def domainHatOne : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapFHat^[n] μ) atTop (nhds diracOne)}
/-- Definitional expansion of `domainOne`. -/
theorem domainOne_def : domainOne =
    {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapF^[n] μ) atTop (nhds diracOne)} := by rfl
/-- Definitional expansion of `domainHatOne`. -/
theorem domainHatOne_def : domainHatOne =
    {μ ∈ stationaryMeasures | Tendsto (fun n ↦ colMapFHat^[n] μ) atTop (nhds diracOne)} := by rfl
/-- Membership characterization for `domainOne`. -/
@[simp, grind =] theorem mem_domainOne_iff {μ : ProbabilityMeasure (ℕ → Bool)} :
    μ ∈ domainOne ↔
      μ ∈ stationaryMeasures ∧ Tendsto (fun n ↦ colMapF^[n] μ) atTop (nhds diracOne) := by rfl
/-- Membership characterization for `domainHatOne`. -/
@[simp, grind =] theorem mem_domainHatOne_iff {μ : ProbabilityMeasure (ℕ → Bool)} :
    μ ∈ domainHatOne ↔
      μ ∈ stationaryMeasures ∧ Tendsto (fun n ↦ colMapFHat^[n] μ) atTop (nhds diracOne) := by rfl
/-- The fixed point `diracOne` belongs to `domainOne`. -/
theorem diracOne_mem_domainOne : diracOne ∈ domainOne := ⟨diracOne_mem_stationaryMeasures, by
  simp_rw [Function.iterate_fixed colMapF_diracOne]; exact tendsto_const_nhds⟩
/-- The fixed point `diracOne` belongs to `domainHatOne`. -/
theorem diracOne_mem_domainHatOne : diracOne ∈ domainHatOne := ⟨diracOne_mem_stationaryMeasures, by
  simp_rw [Function.iterate_fixed colMapFHat_diracOne]; exact tendsto_const_nhds⟩

private lemma meanCol_diracOne : meanCol diracOne = 1 := by
  rw [← prodCol_one_eq_diracOne, meanCol_prodCol]; rfl

private lemma tendsto_diracOne_of_tendsto_meanCol {ν : ℕ → ProbabilityMeasure (ℕ → Bool)}
    (hStat : ∀ n, ν n ∈ stationaryMeasures)
    (hMean : Tendsto (fun n ↦ meanCol (ν n)) atTop (nhds 1)) :
    Tendsto ν atTop (nhds diracOne) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  by_cases h1 : (fun _ : ℕ ↦ true) ∈ F
  · rw [diracOne_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hF.measurableSet,
      Set.indicator_of_mem h1, Pi.one_apply]
    exact limsup_le_of_le (h := Filter.Eventually.of_forall fun _ ↦ prob_le_one)
  · obtain ⟨K, u, hu, hSub⟩ := isOpen_pi_iff.mp hF.isOpen_compl (fun _ ↦ true) h1
    have hR : Tendsto (fun n ↦ (ν n : Measure (ℕ → Bool)).real F) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hMean.const_sub 1).const_mul (K.card : ℝ)) (fun _ ↦ measureReal_nonneg)
        fun n ↦ ?_
      have hFB : F ⊆ ⋃ k ∈ K, {y : ℕ → Bool | y k = false} := fun y hy ↦ by
        by_contra hN; exact hSub (fun k hk ↦ by
          rw [Bool.eq_true_of_not_eq_false fun hF' ↦ hN (Set.mem_biUnion hk hF')]
          exact (hu k hk).2) hy
      refine (measureReal_mono hFB (measure_ne_top (ν n : Measure (ℕ → Bool)) _)).trans
        ((measureReal_biUnion_finset_le K _).trans_eq ?_)
      have hE : ∀ k ∈ K, (ν n : Measure (ℕ → Bool)).real {y : ℕ → Bool | y k = false} =
          1 - meanCol (ν n) := fun k _ ↦ by
        have hMK : MeasurableSet {y : ℕ → Bool | y k = true} :=
          (measurableSet_singleton true).preimage (measurable_pi_apply k)
        rw [show {y : ℕ → Bool | y k = false} = {y | y k = true}ᶜ by ext; simp,
          probReal_compl_eq_one_sub hMK, meanCol_eq_eval (hStat n) k]
      rw [Finset.sum_congr rfl hE, Finset.sum_const, nsmul_eq_mul]
    have hZ : Tendsto (fun n ↦ (ν n : Measure (ℕ → Bool)) F) atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero, MeasureTheory.measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ F)] using ENNReal.tendsto_ofReal hR
    rw [hZ.limsup_eq]; exact zero_le

/-- A stationary column law `μ` belongs to `domainOne` iff `meanCol (colMapF^[n] μ) → 1`. -/
theorem mem_domainOne_iff_meanCol_tendsto_one {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) :
    μ ∈ domainOne ↔ Tendsto (fun n ↦ meanCol (colMapF^[n] μ)) atTop (nhds 1) :=
  ⟨fun ⟨_, hT⟩ ↦ meanCol_diracOne ▸ continuous_meanCol.continuousAt.tendsto.comp hT,
    fun hM ↦ ⟨hμ, tendsto_diracOne_of_tendsto_meanCol
      (colMapF_iterate_mem_stationaryMeasures hμ) hM⟩⟩
/-- A stationary column law `μ` belongs to `domainHatOne` iff `meanCol (colMapFHat^[n] μ) → 1`. -/
theorem mem_domainHatOne_iff_meanCol_tendsto_one {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) :
    μ ∈ domainHatOne ↔ Tendsto (fun n ↦ meanCol (colMapFHat^[n] μ)) atTop (nhds 1) :=
  ⟨fun ⟨_, hT⟩ ↦ meanCol_diracOne ▸ continuous_meanCol.continuousAt.tendsto.comp hT,
    fun hM ↦ ⟨hμ, tendsto_diracOne_of_tendsto_meanCol
      (colMapFHat_iterate_mem_stationaryMeasures hμ) hM⟩⟩
/-- Every homogeneous Bernoulli column law `prodCol p` with `p > critAb` belongs to `domainOne`. -/
theorem prodCol_mem_domainOne_of_gt {p : unitInterval} (hp : critAb < (p : ℝ)) :
    prodCol p ∈ domainOne :=
  (mem_domainOne_iff_meanCol_tendsto_one (prodCol_mem_stationaryMeasures p)).mpr <| by
    simpa only [← probAb_eq_meanCol_iterate] using probAb_tendsto_one_of_gt hp

/-! ### Optimal `[0, 1]` Payout Outcome and Almost-Sure Uniqueness (`minmax.tex` L659–663) -/

namespace GameGraph
variable {V : Type*} (G : GameGraph V) [IsGameGraph G]

/-- On every finite acyclic game-graph, there exists a boundary outcome whose payout equals the
minimax game value. -/
theorem exists_boundary_eq_sup_inf (u : G.boundary → ℝ) :
    ∃ v : G.boundary, u v = Finset.univ.sup' Finset.univ_nonempty fun σ₁ : G.AliceStrategy ↦
      Finset.univ.inf' Finset.univ_nonempty fun σ₂ : G.BobStrategy ↦ u (G.outcome σ₁ σ₂) := by
  obtain ⟨σ₁, _, hSup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun σ₁ : G.AliceStrategy ↦
    Finset.univ.inf' Finset.univ_nonempty fun σ₂ : G.BobStrategy ↦ u (G.outcome σ₁ σ₂)
  obtain ⟨σ₂, _, hInf⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun σ₂ : G.BobStrategy ↦ u (G.outcome σ₁ σ₂)
  exact ⟨G.outcome σ₁ σ₂, by rw [hSup, hInf]⟩
/-- When `u` is injective, there is a unique boundary outcome attaining the minimax game value. -/
theorem existsUnique_boundary_eq_sup_inf_of_injective {u : G.boundary → ℝ}
    (hu : Function.Injective u) :
    ∃! v : G.boundary, u v = Finset.univ.sup' Finset.univ_nonempty fun σ₁ : G.AliceStrategy ↦
      Finset.univ.inf' Finset.univ_nonempty fun σ₂ : G.BobStrategy ↦ u (G.outcome σ₁ σ₂) := by
  obtain ⟨v, hv⟩ := G.exists_boundary_eq_sup_inf u; exact ⟨v, hv, fun w hw ↦ hu (hw.trans hv.symm)⟩
/-- Under i.i.d. uniform `[0, 1]` payouts on `G.boundary`, there is almost surely a unique
boundary outcome attaining the minimax game value. -/
theorem ae_existsUnique_boundary_eq_sup_inf :
    ∀ᵐ u ∂(uniformIccProdMeasure G.boundary),
      ∃! v : G.boundary, u v = Finset.univ.sup' Finset.univ_nonempty fun σ₁ : G.AliceStrategy ↦
        Finset.univ.inf' Finset.univ_nonempty fun σ₂ : G.BobStrategy ↦ u (G.outcome σ₁ σ₂) := by
  have : Finite G.boundary := G.finite_boundary
  have : Countable G.boundary := Finite.to_countable
  have : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hPair : ∀ᵐ u ∂(uniformIccProdMeasure G.boundary),
      ∀ (v₁ : G.boundary) (v₂ : {w : G.boundary // v₁ ≠ w}), u v₁ ≠ u v₂.1 := by
    rw [ae_all_iff]; intro v₁; rw [ae_all_iff]; intro v₂; rw [uniformIccProdMeasure_def]
    exact TauCeti.Probability.ae_eval_ne_eval_infinitePi _ v₂.2
  filter_upwards [hPair] with u hu
  exact G.existsUnique_boundary_eq_sup_inf_of_injective fun v₁ v₂ hEq ↦
    by_contra fun hNe ↦ hu v₁ ⟨v₂, hNe⟩ hEq

end GameGraph

/-! ### Convergence in Probability of $U^{\rm Ab}_t$ and $U^{\rm aB}_t$ (`minmax.tex` L653) -/

/-- Shift covariance of `caUAb`: translating the evaluation site by `(i₀, j₀)` corresponds to
translating the initial configuration by `(2 ^ (t / 2) * i₀, j₀)`. -/
theorem caUAb_shift (t : ℕ) (u : ℕ × ℕ → ℝ) (i₀ j₀ i j : ℕ) :
    caUAb t u (i₀ + i, j₀ + j) =
      caUAb t (fun r ↦ u (2 ^ (t / 2) * i₀ + r.1, j₀ + r.2)) (i, j) := by
  induction t generalizing i₀ i j with
  | zero => rw [caUAb_def, caUAb_def, caUEvol_zero, caUEvol_zero]; simp
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 0
    · rw [caUAb_def, caUAb_def, caUEvol_succ_even _ _ k hk, caUEvol_succ_even _ _ k hk,
        stepUA_def, stepUA_def, ← caUAb_def, ← caUAb_def, show 2 * (i₀ + i) = 2 * i₀ + 2 * i by
          ring, show 2 * i₀ + 2 * i + 1 = 2 * i₀ + (2 * i + 1) by ring, ih (2 * i₀) (2 * i) j,
        ih (2 * i₀) (2 * i + 1) j, show (k + 1) / 2 = k / 2 + 1 by omega]
      simp_rw [show ∀ r : ℕ × ℕ, (2 ^ (k / 2) * (2 * i₀) + r.1, j₀ + r.2) =
        (2 ^ (k / 2 + 1) * i₀ + r.1, j₀ + r.2) from fun _ ↦ by congr 1; rw [pow_succ]; ring]
    · rw [caUAb_def, caUAb_def, caUEvol_succ_odd _ _ k hk, caUEvol_succ_odd _ _ k hk, stepUb_def,
        stepUb_def, ← caUAb_def, ← caUAb_def, show j₀ + j + 1 = j₀ + (j + 1) by ring, ih i₀ i j,
        ih i₀ i (j + 1), show (k + 1) / 2 = k / 2 by omega]

/-- Shift covariance of `caUaB`: translating the evaluation site by `(i₀, j₀)` corresponds to
translating the initial configuration by `(i₀, 2 ^ ((t + 1) / 2) * j₀)`. -/
theorem caUaB_shift (t : ℕ) (u : ℕ × ℕ → ℝ) (i₀ j₀ i j : ℕ) :
    caUaB t u (i₀ + i, j₀ + j) =
      caUaB t (fun r ↦ u (i₀ + r.1, 2 ^ ((t + 1) / 2) * j₀ + r.2)) (i, j) := by
  induction t generalizing j₀ i j with
  | zero => rw [caUaB_def, caUaB_def, caUEvol_zero, caUEvol_zero]; simp
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 0
    · rw [caUaB_def, caUaB_def, caUEvol_succ_even _ _ k hk, caUEvol_succ_even _ _ k hk, stepUa_def,
        stepUa_def, ← caUaB_def, ← caUaB_def, show i₀ + i + 1 = i₀ + (i + 1) by ring, ih j₀ i j,
        ih j₀ (i + 1) j, show (k + 1 + 1) / 2 = (k + 1) / 2 by omega]
    · rw [caUaB_def, caUaB_def, caUEvol_succ_odd _ _ k hk, caUEvol_succ_odd _ _ k hk,
        stepUB_def, stepUB_def, ← caUaB_def, ← caUaB_def, show 2 * (j₀ + j) = 2 * j₀ + 2 * j by
          ring, show 2 * j₀ + 2 * j + 1 = 2 * j₀ + (2 * j + 1) by ring, ih (2 * j₀) i (2 * j),
        ih (2 * j₀) i (2 * j + 1), show (k + 1 + 1) / 2 = (k + 1) / 2 + 1 by omega]
      simp_rw [show ∀ r : ℕ × ℕ, (i₀ + r.1, 2 ^ ((k + 1) / 2) * (2 * j₀) + r.2) =
        (i₀ + r.1, 2 ^ ((k + 1) / 2 + 1) * j₀ + r.2) from fun _ ↦ by congr 1; rw [pow_succ]; ring]

private lemma map_shift_uniformIccProdMeasure (a b : ℕ) :
    (uniformIccProdMeasure (ℕ × ℕ)).map (fun (u : ℕ × ℕ → ℝ) (r : ℕ × ℕ) ↦ u (a + r.1, b + r.2)) =
      uniformIccProdMeasure (ℕ × ℕ) := by
  have : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  rw [uniformIccProdMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj fun r₁ r₂ h ↦
    Prod.ext (by have := (Prod.ext_iff.mp h).1; omega) (by have := (Prod.ext_iff.mp h).2; omega)

private lemma measurable_caUAb_eval (t : ℕ) (q : ℕ × ℕ) :
    Measurable (fun u : ℕ × ℕ → ℝ ↦ caUAb t u q) :=
  (measurable_pi_apply q).comp (measurable_caUEvol measurable_stepUA measurable_stepUb t)
private lemma measurable_caUaB_eval (t : ℕ) (q : ℕ × ℕ) :
    Measurable (fun u : ℕ × ℕ → ℝ ↦ caUaB t u q) :=
  (measurable_pi_apply q).comp (measurable_caUEvol measurable_stepUa measurable_stepUB t)

/-- Spatial stationarity of the single-site marginal law of `caUAb t`. -/
theorem map_caUAb_uniformIccProdMeasure (t : ℕ) (q : ℕ × ℕ) :
    (uniformIccProdMeasure (ℕ × ℕ)).map (fun u ↦ caUAb t u q) =
      (uniformIccProdMeasure (ℕ × ℕ)).map (fun u ↦ caUAb t u (0, 0)) := by
  rw [show (fun u ↦ caUAb t u q) = (fun u ↦ caUAb t u (0, 0)) ∘
      (fun u r ↦ u (2 ^ (t / 2) * q.1 + r.1, q.2 + r.2)) by
      ext u; simpa using caUAb_shift t u q.1 q.2 0 0,
    ← Measure.map_map (measurable_caUAb_eval t (0, 0))
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), map_shift_uniformIccProdMeasure]
/-- Spatial stationarity of the single-site marginal law of `caUaB t`. -/
theorem map_caUaB_uniformIccProdMeasure (t : ℕ) (q : ℕ × ℕ) :
    (uniformIccProdMeasure (ℕ × ℕ)).map (fun u ↦ caUaB t u q) =
      (uniformIccProdMeasure (ℕ × ℕ)).map (fun u ↦ caUaB t u (0, 0)) := by
  rw [show (fun u ↦ caUaB t u q) = (fun u ↦ caUaB t u (0, 0)) ∘
      (fun u r ↦ u (q.1 + r.1, 2 ^ ((t + 1) / 2) * q.2 + r.2)) by
      ext u; simpa using caUaB_shift t u q.1 q.2 0 0,
    ← Measure.map_map (measurable_caUaB_eval t (0, 0))
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), map_shift_uniformIccProdMeasure]

private lemma critAb_lt_one_aux : critAb < 1 :=
  (critAb_le_of_tendsto_one (p := ⟨15 / 16, by norm_num, by norm_num⟩)
    (probAb_tendsto_one_of_gt_seven_eighths (by norm_num))).trans_lt (by norm_num)
private lemma critaB_pos_aux : 0 < critaB :=
  lt_of_lt_of_le (by norm_num) (le_critaB_of_tendsto_zero (p := ⟨1 / 32, by norm_num, by norm_num⟩)
    (probaB_tendsto_zero_of_lt_one_sixteenth (by norm_num)))

private lemma tendsto_caU_measureReal_zero_of_cdf (caU : ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ))
    (hMeas : ∀ t q, Measurable (fun u : ℕ × ℕ → ℝ ↦ caU t u q))
    (hMap : ∀ t q, (uniformIccProdMeasure (ℕ × ℕ)).map (fun u ↦ caU t u q) =
      (uniformIccProdMeasure (ℕ × ℕ)).map (fun u ↦ caU t u (0, 0)))
    (hOddMin : ∀ n u, caU (2 * n + 1) u (0, 0) =
      min (caU (2 * n) u (0, 0)) (caU (2 * n) u (0, 1)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (F : ℕ → ℝ → ℝ)
    (hCDF : ∀ (n : ℕ) (p : unitInterval),
      F n (p : ℝ) = (uniformIccProdMeasure (ℕ × ℕ)).real {u | caU (2 * n) u (0, 0) ≤ (p : ℝ)})
    (hZero : ∀ {p : unitInterval}, (p : ℝ) < c → Tendsto (fun n ↦ F n (p : ℝ)) atTop (nhds 0))
    (hOne : ∀ {p : unitInterval}, c < (p : ℝ) → Tendsto (fun n ↦ F n (p : ℝ)) atTop (nhds 1))
    (q : ℕ × ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ (uniformIccProdMeasure (ℕ × ℕ)).real {u | ε ≤ |caU t u q - c|})
      atTop (nhds 0) := by
  let P := uniformIccProdMeasure (ℕ × ℕ)
  have hTail : MeasurableSet {x : ℝ | ε ≤ |x - c|} := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hShift (t : ℕ) (r : ℕ × ℕ) :
      P.real {u | ε ≤ |caU t u r - c|} = P.real {u | ε ≤ |caU t u (0, 0) - c|} := by
    have h := congrArg (fun μ : Measure ℝ ↦ (μ {x | ε ≤ |x - c|}).toReal) (hMap t r)
    rwa [Measure.map_apply (hMeas t r) hTail, Measure.map_apply (hMeas t (0, 0)) hTail] at h
  change Tendsto (fun t ↦ P.real {u | ε ≤ |caU t u q - c|}) atTop (nhds 0)
  simp_rw [fun t ↦ hShift t q]
  have hEven : Tendsto (fun n ↦ P.real {u | ε ≤ |caU (2 * n) u (0, 0) - c|}) atTop (nhds 0) := by
    let δ : ℝ := min (ε / 2) (min c (1 - c))
    have hδ0 : 0 < δ := lt_min (half_pos hε) (lt_min hc0 (sub_pos.mpr hc1))
    have hδE : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    let pL : unitInterval := ⟨c - δ, sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)),
      by linarith⟩
    let pH : unitInterval := ⟨c + δ, by linarith,
      by linarith [(min_le_right (ε / 2) (min c (1 - c))).trans (min_le_right c (1 - c))]⟩
    have hLim : Tendsto (fun n ↦ F n (pL : ℝ) + (1 - F n (pH : ℝ))) atTop (nhds 0) := by
      simpa using (hZero (p := pL) (show c - δ < c by linarith)).add
        ((hOne (p := pH) (show c < c + δ by linarith)).const_sub 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hSub : {u : ℕ × ℕ → ℝ | ε ≤ |caU (2 * n) u (0, 0) - c|} ⊆
        {u | caU (2 * n) u (0, 0) ≤ (pL : ℝ)} ∪ {u | caU (2 * n) u (0, 0) ≤ (pH : ℝ)}ᶜ :=
      fun u (hu : ε ≤ _) ↦ (le_abs.mp hu).elim (fun h ↦ Or.inr fun hLe : _ ≤ c + δ ↦ by linarith)
        fun h ↦ Or.inl (show _ ≤ c - δ by linarith)
    refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [probReal_compl_eq_one_sub (measurableSet_le (hMeas (2 * n) (0, 0)) measurable_const),
      ← hCDF n pL, ← hCDF n pH]
  have hOdd : Tendsto (fun n ↦ P.real {u | ε ≤ |caU (2 * n + 1) u (0, 0) - c|}) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hEven.const_mul 2) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hSub : {u : ℕ × ℕ → ℝ | ε ≤ |caU (2 * n + 1) u (0, 0) - c|} ⊆
        {u | ε ≤ |caU (2 * n) u (0, 0) - c|} ∪ {u | ε ≤ |caU (2 * n) u (0, 1) - c|} :=
      fun u (hu : ε ≤ _) ↦ by
        rw [hOddMin n u] at hu
        exact (le_total (caU (2 * n) u (0, 0)) (caU (2 * n) u (0, 1))).elim
          (fun h ↦ Or.inl (by rwa [min_eq_left h] at hu))
          fun h ↦ Or.inr (by rwa [min_eq_right h] at hu)
    refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [hShift (2 * n) (0, 1)]; ring
  intro s hs; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hEven hs)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hOdd hs)
  refine eventually_atTop.mpr ⟨2 * max N₀ N₁, fun t ht ↦ ?_⟩
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · exact hN₀ n (by have := le_max_left N₀ N₁; omega)
  · exact hN₁ n (by have := le_max_right N₀ N₁; omega)

/-- For every lattice site `q` and `ε > 0`, `(uniformIccProdMeasure (ℕ × ℕ)).real` of
`{|caUAb t u q - critAb| ≥ ε}` tends to `0` as `t → ∞`. -/
theorem tendsto_caUAb_measureReal_zero (q : ℕ × ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ (uniformIccProdMeasure (ℕ × ℕ)).real {u | ε ≤ |caUAb t u q - critAb|})
      atTop (nhds 0) :=
  tendsto_caU_measureReal_zero_of_cdf caUAb measurable_caUAb_eval map_caUAb_uniformIccProdMeasure
    (fun n u ↦ by rw [caUAb_def, caUEvol_succ_odd _ _ (2 * n) (by omega), stepUb_def, ← caUAb_def])
    critAb_pos critAb_lt_one_aux probAb probAb_eq_caUAb
    probAb_tendsto_zero_of_lt probAb_tendsto_one_of_gt q hε
/-- Convergence in probability of `caUAb t · q` to `critAb` as `t → ∞` at every site `q`. -/
theorem tendstoInMeasure_caUAb_critAb (q : ℕ × ℕ) :
    TendstoInMeasure (uniformIccProdMeasure (ℕ × ℕ)) (fun t u ↦ caUAb t u q)
      atTop (fun _ ↦ critAb) :=
  tendstoInMeasure_iff_measureReal_norm.mpr fun _ hε ↦ by
    simpa only [Real.norm_eq_abs] using tendsto_caUAb_measureReal_zero q hε
/-- For every lattice site `q` and `ε > 0`, `(uniformIccProdMeasure (ℕ × ℕ)).real` of
`{|caUaB t u q - critaB| ≥ ε}` tends to `0` as `t → ∞`. -/
theorem tendsto_caUaB_measureReal_zero (q : ℕ × ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ (uniformIccProdMeasure (ℕ × ℕ)).real {u | ε ≤ |caUaB t u q - critaB|})
      atTop (nhds 0) :=
  tendsto_caU_measureReal_zero_of_cdf caUaB measurable_caUaB_eval map_caUaB_uniformIccProdMeasure
    (fun n u ↦ by rw [caUaB_def, caUEvol_succ_odd _ _ (2 * n) (by omega), stepUB_def, ← caUaB_def])
    critaB_pos_aux critaB_lt_one probaB probaB_eq_caUaB
    probaB_tendsto_zero_of_lt probaB_tendsto_one_of_gt q hε
/-- Convergence in probability of `caUaB t · q` to `critaB` as `t → ∞` at every site `q`. -/
theorem tendstoInMeasure_caUaB_critaB (q : ℕ × ℕ) :
    TendstoInMeasure (uniformIccProdMeasure (ℕ × ℕ)) (fun t u ↦ caUaB t u q)
      atTop (fun _ ↦ critaB) :=
  tendstoInMeasure_iff_measureReal_norm.mpr fun _ hε ↦ by
    simpa only [Real.norm_eq_abs] using tendsto_caUaB_measureReal_zero q hε

/-- Alternating `[0, 1]` cellular automaton obtained by taking the pairwise vertical `max` at odd
times and the binary horizontal `min` at even times. -/
def caUAbCaptionSwap : ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) :=
  caUEvol (fun u q ↦ min (u (2 * q.1, q.2)) (u (2 * q.1 + 1, q.2)))
    (fun u q ↦ max (u (q.1, q.2)) (u (q.1, q.2 + 1)))
/-- Definitional equation for `caUAbCaptionSwap`. -/
theorem caUAbCaptionSwap_def (t : ℕ) (u : ℕ × ℕ → ℝ) :
    caUAbCaptionSwap t u =
      caUEvol (fun v q ↦ min (v (2 * q.1, q.2)) (v (2 * q.1 + 1, q.2)))
        (fun v q ↦ max (v (q.1, q.2)) (v (q.1, q.2 + 1))) t u := by rfl

/-- Counterexample showing that interchanging `min` and `max` between odd and even steps alters
the two-step cumulative distribution relative to `probAb`. -/
theorem exists_caUAbCaptionSwap_prob_ne_probAb :
    ∃ (n : ℕ) (p : unitInterval),
      (uniformIccProdMeasure (ℕ × ℕ)).real {u | caUAbCaptionSwap (2 * n) u (0, 0) ≤ (p : ℝ)} ≠
        probAb n (p : ℝ) := by
  let pH : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨1, pH, ?_⟩
  let thr : (ℕ × ℕ → ℝ) → (ℕ × ℕ → Bool) := fun u q ↦ decide (u q ≤ (pH : ℝ))
  have hMThr : Measurable thr := by
    have h1 : Measurable fun r : ℝ ↦ decide (r ≤ (pH : ℝ)) := by
      rw [show (fun r : ℝ ↦ decide (r ≤ (pH : ℝ))) = fun r ↦ if r ≤ (pH : ℝ) then true else false
        by ext r; by_cases h : r ≤ (pH : ℝ) <;> simp [h]]
      exact Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact Measurable.of_eval fun q ↦ h1.comp (measurable_pi_apply q)
  have hMAB : MeasurableSet {y : ℕ × ℕ → Bool | caAB 2 y (0, 0) = true} :=
    (measurableSet_singleton true).preimage ((measurable_pi_apply (0, 0)).comp (measurable_caAB 2))
  have hPre : {u : ℕ × ℕ → ℝ | caUAbCaptionSwap 2 u (0, 0) ≤ (pH : ℝ)} =
      (flipConfig ∘ thr) ⁻¹' {y | caAB 2 y (0, 0) = true}ᶜ := by
    ext u; change caUAbCaptionSwap 2 u (0, 0) ≤ (pH : ℝ) ↔ caAB 2 (flipConfig (thr u)) (0, 0) ≠ true
    rw [caUAbCaptionSwap_def, caAB_def, show (2 : ℕ) = 1 + 1 from rfl,
      caUEvol_succ_even _ _ 1 (by decide), caUEvol_succ_odd _ _ 0 (by decide), caUEvol_zero,
      caEvol_succ_even _ _ 1 (by decide), caEvol_succ_odd _ _ 0 (by decide), caEvol_zero,
      stepA_def, stepB_def, stepB_def]
    by_cases h0 : u (0, 0) ≤ (pH : ℝ) <;> by_cases h1 : u (0, 1) ≤ (pH : ℝ) <;>
      by_cases h2 : u (1, 0) ≤ (pH : ℝ) <;> by_cases h3 : u (1, 1) ≤ (pH : ℝ) <;>
      simp [thr, flipConfig_apply, min_le_iff, max_le_iff, h0, h1, h2, h3]
  have hL : (uniformIccProdMeasure (ℕ × ℕ)).real
      {u | caUAbCaptionSwap (2 * 1) u (0, 0) ≤ (pH : ℝ)} =
      1 - probAB 1 (unitInterval.symm pH : ℝ) := by
    rw [show 2 * 1 = 2 from rfl, hPre, MeasureTheory.measureReal_def,
      ← Measure.map_apply (measurable_flipConfig.comp hMThr) hMAB.compl,
      ← Measure.map_map measurable_flipConfig hMThr, map_threshold_uniformIccProdMeasure,
      map_flipConfig_bernoulliHomMeasure, ← MeasureTheory.measureReal_def,
      probReal_compl_eq_one_sub hMAB, ← probAB_eq_caAB 1 (unitInterval.symm pH)]
  have hR : probAb 1 (pH : ℝ) = probAB 1 (pH : ℝ) := by rw [probAb_eq_caAb, probAB_eq_caAB]; rfl
  rw [hL, hR, show (1 : ℕ) = 0 + 1 from rfl, probAB_succ 0 (unitInterval.symm pH),
    probAB_zero (unitInterval.symm pH), probAB_succ 0 pH, probAB_zero pH,
    unitInterval.coe_symm_eq, show (pH : ℝ) = 1 / 2 from rfl]
  norm_num

end Papers.arxiv_2409_02660
