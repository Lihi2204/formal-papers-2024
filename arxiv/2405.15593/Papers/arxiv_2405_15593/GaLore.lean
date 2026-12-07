module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v2), https://arxiv.org/abs/2405.15593v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Error Feedback Applied to GaLore

Analytical characterization of the error-feedback mechanism combined with low-rank subspace
projection (GaLore) from Appendix F of `arXiv:2405.15593v2`, formalized under standard Lean axioms
on `Submodule ℝ (EuclideanSpace ℝ (Fin d))` via `Submodule.starProjection`.

## Main declarations

- **Single-step and iterative GaLore error feedback**: `gaLoreEFStep`, `gaLoreEFErrorSeq`.
- **Fixed learning subspace (`L` constant)**: `starProjection_add_eq_of_mem_orthogonal`,
  `gaLoreEFStep_fst_of_mem_orthogonal`, `gaLoreEFStep_snd_of_mem_orthogonal`,
  `gaLoreEFErrorSeq_const_mem_orthogonal`, `gaLoreEFErrorSeq_const_eq_sum`,
  `gaLoreEFErrorSeq_const_of_const_orthogonal`, `norm_gaLoreEFErrorSeq_const_of_const_orthogonal`.
- **Periodically updated learning subspace (`L_t` updated every `T` steps)**: `compOrthProj`,
  `gaLoreEFErrorSeq_eq_sum_compOrthProj`, `compOrthProj_eq_block_of_periodic`,
  `compOrthProj_apply_eq_block_of_periodic`, `gaLoreEFErrorSeq_eq_sum_block_compOrthProj`,
  `gaLoreEF_discard_between_updates`, `gaLoreEF_unloading_at_update`,
  `exists_gaLoreEF_nonzero_unloading`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v2`):
  - `\label{appendix:EF-GaLore}` (Appendix F.1, line 1659): fixed-subspace induction, error-feedback
    discarding, and linear error accumulation in $L^\perp$.
  - `\label{appendix:EF-GaLore}` (Appendix F.1, lines 1661–1663): composed orthogonal-projection
    formula for $e_t$, periodic block collapse via projection idempotence when $L_t$ updates every
    $T$ steps, and accumulated error unloading at step $k T$.

## Formalization Notes

None (note on line 1663 of `arXiv:2405.15593v2`: the upper composition index in the displayed sum
for $a_{kT}$ is written $\overset{t}{\circ}$ for $t = kT - 1$; formalized at the exact index
$kT - 1$ in `gaLoreEF_unloading_at_update`).
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open scoped InnerProductSpace

/-! ### Fixed learning subspace $L$: error-feedback discard and linear accumulation -/

section FixedSubspace

variable {d : ℕ}

/-- One step of GaLore with error feedback on a learning subspace
$L \le \mathbb{R}^d$, mapping previous error $e_{\mathrm{prev}}$ and current gradient $g$ to the
projected optimizer gradient $\mathrm{proj}_L(e_{\mathrm{prev}} + g)$ and updated residual error
$(e_{\mathrm{prev}} + g) - \mathrm{proj}_L(e_{\mathrm{prev}} + g)$. -/
noncomputable def gaLoreEFStep
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ePrev g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (L.starProjection (ePrev + g), (ePrev + g) - L.starProjection (ePrev + g))

/-- Definitional unfolding of `gaLoreEFStep`. -/
theorem gaLoreEFStep_def
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ePrev g : EuclideanSpace ℝ (Fin d)) :
    gaLoreEFStep L ePrev g =
      (L.starProjection (ePrev + g), (ePrev + g) - L.starProjection (ePrev + g)) := rfl

@[simp, grind =]
theorem gaLoreEFStep_fst
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ePrev g : EuclideanSpace ℝ (Fin d)) :
    (gaLoreEFStep L ePrev g).1 = L.starProjection (ePrev + g) := rfl

@[simp, grind =]
theorem gaLoreEFStep_snd
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ePrev g : EuclideanSpace ℝ (Fin d)) :
    (gaLoreEFStep L ePrev g).2 = (ePrev + g) - L.starProjection (ePrev + g) := rfl

/-- The updated GaLore residual error equals $\mathrm{proj}_{L^\perp}(e_{\mathrm{prev}} + g)$. -/
theorem gaLoreEFStep_snd_eq_starProjection_orthogonal
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ePrev g : EuclideanSpace ℝ (Fin d)) :
    (gaLoreEFStep L ePrev g).2 = Lᗮ.starProjection (ePrev + g) := by
  rw [gaLoreEFStep_snd, L.starProjection_orthogonal_val]

/-- The updated GaLore residual error always lies in the orthogonal complement $L^\perp$. -/
theorem gaLoreEFStep_snd_mem_orthogonal
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ePrev g : EuclideanSpace ℝ (Fin d)) :
    (gaLoreEFStep L ePrev g).2 ∈ Lᗮ := by
  rw [gaLoreEFStep_snd_eq_starProjection_orthogonal]
  exact Lᗮ.starProjection_apply_mem _

/-- When $e_{\mathrm{prev}} \in L^\perp$, projecting the accumulator $e_{\mathrm{prev}} + g$ onto
$L$ discards the error-feedback term:
$\mathrm{proj}_L(e_{\mathrm{prev}} + g) = \mathrm{proj}_L(g)$. -/
theorem starProjection_add_eq_of_mem_orthogonal
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {ePrev : EuclideanSpace ℝ (Fin d)}
    (he : ePrev ∈ Lᗮ) (g : EuclideanSpace ℝ (Fin d)) :
    L.starProjection (ePrev + g) = L.starProjection g := by
  rw [map_add, L.starProjection_apply_eq_zero_iff.mpr he, zero_add]

/-- When $e_{\mathrm{prev}} \in L^\perp$, the compressed gradient returned by `gaLoreEFStep`
discards $e_{\mathrm{prev}}$ and equals $\mathrm{proj}_L(g)$. -/
theorem gaLoreEFStep_fst_of_mem_orthogonal
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {ePrev : EuclideanSpace ℝ (Fin d)}
    (he : ePrev ∈ Lᗮ) (g : EuclideanSpace ℝ (Fin d)) :
    (gaLoreEFStep L ePrev g).1 = L.starProjection g := by
  rw [gaLoreEFStep_fst, starProjection_add_eq_of_mem_orthogonal he]

/-- When $e_{\mathrm{prev}} \in L^\perp$, the updated residual error accumulates the orthogonal
gradient component: $e_t = e_{\mathrm{prev}} + \mathrm{proj}_{L^\perp}(g) \in L^\perp$. -/
theorem gaLoreEFStep_snd_of_mem_orthogonal
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {ePrev : EuclideanSpace ℝ (Fin d)}
    (he : ePrev ∈ Lᗮ) (g : EuclideanSpace ℝ (Fin d)) :
    (gaLoreEFStep L ePrev g).2 = ePrev + Lᗮ.starProjection g ∧
      (gaLoreEFStep L ePrev g).2 ∈ Lᗮ := by
  refine ⟨?_, gaLoreEFStep_snd_mem_orthogonal L ePrev g⟩
  rw [gaLoreEFStep_snd, starProjection_add_eq_of_mem_orthogonal he, L.starProjection_orthogonal_val,
    add_sub_assoc]

/-- Error-feedback sequence $(e_t)_{t \ge 0}$ generated by GaLore along a subspace schedule
`L_seq` and gradient sequence `g`, initialized at $e_0 = 0$ with
$e_{t+1} = (e_t + g_{t+1}) - \mathrm{proj}_{L_{t+1}}(e_t + g_{t+1})$. -/
noncomputable def gaLoreEFErrorSeq
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => (gaLoreEFStep (L_seq (t + 1)) (gaLoreEFErrorSeq L_seq g t) (g (t + 1))).2

/-- Definitional unfolding of `gaLoreEFErrorSeq` at $t = 0$. -/
@[simp, grind =]
theorem gaLoreEFErrorSeq_zero
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    gaLoreEFErrorSeq L_seq g 0 = 0 := rfl

/-- Stepwise recurrence of `gaLoreEFErrorSeq`. -/
@[simp, grind =]
theorem gaLoreEFErrorSeq_succ
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaLoreEFErrorSeq L_seq g (t + 1) =
      (gaLoreEFStep (L_seq (t + 1)) (gaLoreEFErrorSeq L_seq g t) (g (t + 1))).2 := rfl

/-- Orthogonal-projection form of the `gaLoreEFErrorSeq` recurrence:
$e_{t+1} = \mathrm{proj}_{L_{t+1}^\perp}(e_t + g_{t+1})$. -/
theorem gaLoreEFErrorSeq_succ_eq_starProjection
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaLoreEFErrorSeq L_seq g (t + 1) =
      (L_seq (t + 1))ᗮ.starProjection (gaLoreEFErrorSeq L_seq g t + g (t + 1)) :=
  gaLoreEFStep_snd_eq_starProjection_orthogonal _ _ _

/-- For every step $t \ge 1$, the GaLore error iterate $e_t$ lies in $(L_t)^\perp$. -/
theorem gaLoreEFErrorSeq_mem_orthogonal
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    gaLoreEFErrorSeq L_seq g t ∈ (L_seq t)ᗮ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [gaLoreEFErrorSeq_succ]
  exact gaLoreEFStep_snd_mem_orthogonal _ _ _

/-- For a fixed learning subspace $L$, every error iterate $e_t$ ($t \ge 0$) belongs to
$L^\perp$. -/
theorem gaLoreEFErrorSeq_const_mem_orthogonal
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaLoreEFErrorSeq (fun _ ↦ L) g t ∈ Lᗮ := by
  cases t with
  | zero => simp
  | succ k => exact gaLoreEFStep_snd_mem_orthogonal _ _ _

/-- For a fixed learning subspace $L$, error feedback is discarded at every step $t \ge 1$:
$\mathrm{proj}_L(e_{t-1} + g_t) = \mathrm{proj}_L(g_t)$. -/
theorem gaLoreEFErrorSeq_const_discard
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    L.starProjection (gaLoreEFErrorSeq (fun _ ↦ L) g (t - 1) + g t) = L.starProjection (g t) :=
  starProjection_add_eq_of_mem_orthogonal (gaLoreEFErrorSeq_const_mem_orthogonal L g (t - 1)) (g t)

/-- Closed-form linear accumulation of error feedback on a fixed learning subspace $L$: starting
from $e_0 = 0$, $e_t = \sum_{i=1}^t \mathrm{proj}_{L^\perp}(g_i)$. -/
theorem gaLoreEFErrorSeq_const_eq_sum
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaLoreEFErrorSeq (fun _ ↦ L) g t =
      ∑ i ∈ Finset.Icc 1 t, Lᗮ.starProjection (g i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gaLoreEFErrorSeq_succ,
      (gaLoreEFStep_snd_of_mem_orthogonal (gaLoreEFErrorSeq_const_mem_orthogonal L g t)
        (g (t + 1))).1,
      ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

/-- Linear growth of GaLore error feedback under a constant orthogonal gradient
$g_i = v \in L^\perp$: $e_t = t \cdot v$. -/
theorem gaLoreEFErrorSeq_const_of_const_orthogonal
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Lᗮ) (t : ℕ) :
    gaLoreEFErrorSeq (fun _ ↦ L) (fun _ ↦ v) t = t • v := by
  rw [gaLoreEFErrorSeq_const_eq_sum]
  have hproj : Lᗮ.starProjection v = v := Lᗮ.starProjection_eq_self_iff.mpr hv
  simp [hproj]

/-- Norm of the accumulated GaLore error grows linearly $\|e_t\| = t \|v\|$ for constant gradient
$v \in L^\perp$. -/
theorem norm_gaLoreEFErrorSeq_const_of_const_orthogonal
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Lᗮ) (t : ℕ) :
    ‖gaLoreEFErrorSeq (fun _ ↦ L) (fun _ ↦ v) t‖ = (t : ℝ) * ‖v‖ := by
  rw [gaLoreEFErrorSeq_const_of_const_orthogonal hv, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast]

end FixedSubspace

/-! ### Time-varying subspace $L_t$ updated every $T$ steps -/

section PeriodicSubspace

variable {d : ℕ}

/-- Ordered composition $\bigcirc_{j=i}^t \mathrm{proj}_{L_j^\perp}$ of orthogonal-complement
projections from step $i$ up to step $t$ (`ContinuousLinearMap.id` when $t < i$). -/
noncomputable def compOrthProj
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  | 0 =>
    if i = 0 then (L_seq 0)ᗮ.starProjection
    else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  | t + 1 =>
    if t + 1 < i then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    else (L_seq (t + 1))ᗮ.starProjection.comp (compOrthProj L_seq i t)

/-- For $t < i$, `compOrthProj L_seq i t` is the identity continuous linear map. -/
theorem compOrthProj_of_lt
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))) {i t : ℕ} (ht : t < i) :
    compOrthProj L_seq i t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  cases t with
  | zero =>
    have hi : i ≠ 0 := Nat.pos_iff_ne_zero.mp ht
    simp [compOrthProj, hi]
  | succ k =>
    simp [compOrthProj, ht]

/-- At $t = i$, `compOrthProj L_seq i i` is the single orthogonal projection
$\mathrm{proj}_{L_i^\perp}$. -/
@[simp, grind =]
theorem compOrthProj_self
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    compOrthProj L_seq i i = (L_seq i)ᗮ.starProjection := by
  cases i with
  | zero => simp [compOrthProj]
  | succ k =>
    rw [compOrthProj, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _),
      compOrthProj_of_lt L_seq (Nat.lt_succ_self k), ContinuousLinearMap.comp_id]

/-- Stepwise left composition of `compOrthProj` when $i \le t$:
$\bigcirc_{j=i}^{t+1} \mathrm{proj}_{L_j^\perp} =
\mathrm{proj}_{L_{t+1}^\perp} \circ \bigcirc_{j=i}^t \mathrm{proj}_{L_j^\perp}$. -/
theorem compOrthProj_succ_of_le
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))) {i t : ℕ} (hit : i ≤ t) :
    compOrthProj L_seq i (t + 1) =
      (L_seq (t + 1))ᗮ.starProjection.comp (compOrthProj L_seq i t) := by
  rw [compOrthProj, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Absorbing an extra outer projection $\mathrm{proj}_{L_t^\perp}$ into `compOrthProj L_seq i t`
for $i \le t$ by idempotence of orthogonal projections. -/
theorem starProjection_orthogonal_comp_compOrthProj
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))) {i t : ℕ} (hit : i ≤ t) :
    (L_seq t)ᗮ.starProjection.comp (compOrthProj L_seq i t) = compOrthProj L_seq i t := by
  have hidem : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      P.starProjection.comp P.starProjection = P.starProjection :=
    fun P ↦ P.isIdempotentElem_starProjection
  rcases hit.eq_or_lt with rfl | hlt
  · rw [compOrthProj_self, hidem]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hik : i ≤ k := by omega
    rw [compOrthProj_succ_of_le L_seq hik, ← ContinuousLinearMap.comp_assoc, hidem]

/-- Exact unrolled error-feedback identity for a time-varying subspace sequence `L_seq`:
starting from $e_0 = 0$, $e_t = \sum_{i=1}^t (\bigcirc_{j=i}^t \mathrm{proj}_{L_j^\perp})(g_i)$. -/
theorem gaLoreEFErrorSeq_eq_sum_compOrthProj
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaLoreEFErrorSeq L_seq g t =
      ∑ i ∈ Finset.Icc 1 t, compOrthProj L_seq i t (g i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gaLoreEFErrorSeq_succ_eq_starProjection, ih, map_add, map_sum,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 t), compOrthProj_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    rw [compOrthProj_succ_of_le L_seq hit, ContinuousLinearMap.comp_apply]

/-- Periodic block-collapsed operator identity: when the learning subspace is updated only at
multiples of $T > 0$ (`L_seq s = L_seq ((s / T) * T)`), idempotence of orthogonal projections
collapses $\bigcirc_{j=i}^t \mathrm{proj}_{L_j^\perp}$ to
$\bigcirc_{j = \lfloor i / T \rfloor}^{\lfloor t / T \rfloor} \mathrm{proj}_{L_{j T}^\perp}$
whenever $i \le t$. -/
theorem compOrthProj_eq_block_of_periodic
    {L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))} {T : ℕ}
    (hT : 0 < T) (hperiod : ∀ s, L_seq s = L_seq ((s / T) * T))
    {i t : ℕ} (hit : i ≤ t) :
    compOrthProj L_seq i t =
      compOrthProj (fun j ↦ L_seq (j * T)) (i / T) (t / T) := by
  induction t with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hit
    subst hi0
    simp only [Nat.zero_div, compOrthProj_self, zero_mul]
  | succ t ih =>
    rcases hit.eq_or_lt with rfl | hlt
    · rw [compOrthProj_self, compOrthProj_self, hperiod (t + 1)]
    · have hit' : i ≤ t := Nat.lt_succ_iff.mp hlt
      have hdiv_le : i / T ≤ t / T := Nat.div_le_div_right hit'
      rw [compOrthProj_succ_of_le L_seq hit', ih hit', hperiod (t + 1)]
      have hmod := Nat.mod_lt t hT
      have hdecomp : t = T * (t / T) + t % T := (Nat.div_add_mod t T).symm
      by_cases hrem : t % T + 1 < T
      · have hdiv_eq : (t + 1) / T = t / T := by
          have h1 : t + 1 = (t % T + 1) + T * (t / T) := by omega
          rw [h1, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hrem, zero_add]
        rw [hdiv_eq]
        exact starProjection_orthogonal_comp_compOrthProj (fun j ↦ L_seq (j * T)) hdiv_le
      · have hrem_eq : t % T + 1 = T := by omega
        have hdiv_succ : (t + 1) / T = t / T + 1 := by
          have h1 : t + 1 = T * (t / T + 1) := by
            calc t + 1 = T * (t / T) + (t % T + 1) := by omega
              _ = T * (t / T) + T := by rw [hrem_eq]
              _ = T * (t / T + 1) := by ring
          rw [h1, Nat.mul_div_right _ hT]
        rw [hdiv_succ, compOrthProj_succ_of_le (fun j ↦ L_seq (j * T)) hdiv_le]

/-- Vector-applied form of `compOrthProj_eq_block_of_periodic`. -/
theorem compOrthProj_apply_eq_block_of_periodic
    {L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))} {T : ℕ}
    (hT : 0 < T) (hperiod : ∀ s, L_seq s = L_seq ((s / T) * T))
    {i t : ℕ} (hit : i ≤ t) (v : EuclideanSpace ℝ (Fin d)) :
    compOrthProj L_seq i t v =
      compOrthProj (fun j ↦ L_seq (j * T)) (i / T) (t / T) v := by
  rw [compOrthProj_eq_block_of_periodic hT hperiod hit]

/-- Periodic block-collapsed GaLore error-feedback formula: when $L_s = L_{\lfloor s / T \rfloor T}$
for all $s$ ($T > 0$),
$e_t = \sum_{i=1}^t (\bigcirc_{j = \lfloor i / T \rfloor}^{\lfloor t / T \rfloor}
\mathrm{proj}_{L_{j T}^\perp})(g_i)$. -/
theorem gaLoreEFErrorSeq_eq_sum_block_compOrthProj
    {L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))} {T : ℕ}
    (hT : 0 < T) (hperiod : ∀ s, L_seq s = L_seq ((s / T) * T))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaLoreEFErrorSeq L_seq g t =
      ∑ i ∈ Finset.Icc 1 t,
        compOrthProj (fun j ↦ L_seq (j * T)) (i / T) (t / T) (g i) := by
  rw [gaLoreEFErrorSeq_eq_sum_compOrthProj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact compOrthProj_apply_eq_block_of_periodic hT hperiod (Finset.mem_Icc.mp hi).2 (g i)

/-- Between subspace updates ($t \ge 1$ with $t \bmod T \ne 0$ under
$L_s = L_{\lfloor s / T \rfloor T}$), the accumulated error $e_{t-1}$ is orthogonal to $L_t$ and
is completely discarded by the GaLore projection:
$\mathrm{proj}_{L_t}(g_t + e_{t-1}) = \mathrm{proj}_{L_t}(g_t)$. -/
theorem gaLoreEF_discard_between_updates
    {L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d))} {T : ℕ}
    (hT : 0 < T) (hperiod : ∀ s, L_seq s = L_seq ((s / T) * T))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (hmod : t % T ≠ 0) :
    (L_seq t).starProjection (g t + gaLoreEFErrorSeq L_seq g (t - 1)) =
      (L_seq t).starProjection (g t) := by
  rw [add_comm]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · have hm1 : 1 ≤ t - 1 := by omega
    have hdiv : (t - 1) / T = t / T := by
      have hdecomp : t = T * (t / T) + t % T := (Nat.div_add_mod t T).symm
      have hrem_pos : 0 < t % T := Nat.pos_of_ne_zero hmod
      have hrem_lt : t % T - 1 < T := by
        have := Nat.mod_lt t hT
        omega
      have ht1 : t - 1 = (t % T - 1) + T * (t / T) := by omega
      rw [ht1, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hrem_lt, zero_add]
    have hL : L_seq t = L_seq (t - 1) := by
      rw [hperiod t, hperiod (t - 1), hdiv]
    rw [hL]
    exact starProjection_add_eq_of_mem_orthogonal
      (gaLoreEFErrorSeq_mem_orthogonal L_seq g hm1) (g t)

/-- Subspace-update unloading identity at step $k T$: when the learning subspace updates to
$L_{k T}$, the projected accumulator unloads all previously accumulated orthogonal gradient
components at once:
$\mathrm{proj}_{L_{k T}}(g_{k T} + e_{k T - 1}) = \mathrm{proj}_{L_{k T}}(g_{k T}) +
\sum_{i=1}^{k T - 1} \mathrm{proj}_{L_{k T}}((\bigcirc_{j=i}^{k T - 1}
\mathrm{proj}_{L_j^\perp})(g_i))$. -/
theorem gaLoreEF_unloading_at_update
    (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k T : ℕ) :
    (L_seq (k * T)).starProjection (g (k * T) + gaLoreEFErrorSeq L_seq g (k * T - 1)) =
      (L_seq (k * T)).starProjection (g (k * T)) +
        ∑ i ∈ Finset.Icc 1 (k * T - 1),
          (L_seq (k * T)).starProjection (compOrthProj L_seq i (k * T - 1) (g i)) := by
  rw [gaLoreEFErrorSeq_eq_sum_compOrthProj, map_add, map_sum]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` with update period $T = 2$: a gradient sequence
orthogonal to the initial learning subspace accumulates linearly with zero effect at step $1$, and
unloads a strictly nonzero update of norm $2$ at the subspace-update step $t = 2$. -/
theorem exists_gaLoreEF_nonzero_unloading :
    ∃ (L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (g : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ s, L_seq s = L_seq ((s / 2) * 2)) ∧
      (L_seq 1).starProjection (g 1 + gaLoreEFErrorSeq L_seq g 0) = 0 ∧
      ‖gaLoreEFErrorSeq L_seq g 1‖ = 1 ∧
      (L_seq 2).starProjection (g 2 + gaLoreEFErrorSeq L_seq g 1) =
        WithLp.toLp 2 ![0, 2] := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let L₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let L₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₁
  let L_seq : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun s ↦
    if s / 2 = 0 then L₀ else L₁
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₁
  have hperiod : ∀ s, L_seq s = L_seq ((s / 2) * 2) := by
    intro s
    have hdiv : (s / 2 * 2) / 2 = s / 2 := Nat.mul_div_left (s / 2) (by decide : 0 < 2)
    dsimp only [L_seq]
    rw [hdiv]
  have horth : e₁ ∈ L₀ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁]
  have hL1 : L_seq 1 = L₀ := by simp [L_seq]
  have hL2 : L_seq 2 = L₁ := by simp [L_seq]
  have hstep1_proj : (L_seq 1).starProjection (g 1 + gaLoreEFErrorSeq L_seq g 0) = 0 := by
    rw [gaLoreEFErrorSeq_zero, add_zero, hL1]
    exact L₀.starProjection_apply_eq_zero_iff.mpr horth
  have he1 : gaLoreEFErrorSeq L_seq g 1 = e₁ := by
    dsimp only [g]
    rw [gaLoreEFErrorSeq_succ, gaLoreEFErrorSeq_zero, hL1, gaLoreEFStep_snd, zero_add,
      L₀.starProjection_apply_eq_zero_iff.mpr horth, sub_zero]
  have hnorm1 : ‖gaLoreEFErrorSeq L_seq g 1‖ = 1 := by
    rw [he1]
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [e₁]
    nlinarith [norm_nonneg e₁]
  have hstep2 : (L_seq 2).starProjection (g 2 + gaLoreEFErrorSeq L_seq g 1) =
      WithLp.toLp 2 ![0, 2] := by
    have hmem : g 2 + e₁ ∈ L₁ := L₁.add_mem (Submodule.mem_span_singleton_self e₁)
      (Submodule.mem_span_singleton_self e₁)
    rw [he1, hL2, L₁.starProjection_eq_self_iff.mpr hmem]
    ext i
    fin_cases i
    · simp [g, e₁]
    · simp [g, e₁]; norm_num
  exact ⟨L_seq, g, hperiod, hstep1_proj, hnorm1, hstep2⟩

end PeriodicSubspace

end Papers.arxiv_2405_15593
