module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.CollisionDynamics

/-!
# Inelastic Hard-Sphere Flows for Three Particles

Formalization of $r$-inelastic hard-sphere trajectories `IsHardSphereFlowOn` and
`IsHardSphereFlowFrom`, phase-space invariance, energy monotonicity, summability of squared normal
relative velocities, uniform speed bounds, particle relabeling invariance, and trajectory
uniqueness from Section 2.1 of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic
hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.inContact`, `otherPairsInterior`, `preCollisionState`,
  `IsHardSphereFlowOn`, `IsHardSphereFlowFrom`.
- `IsHardSphereFlowOn.inContact_at`, `IsHardSphereFlowOn.otherPairsInterior_at`,
  `IsHardSphereFlowOn.mem_phaseSpace_at`, `IsHardSphereFlowOn.mem_phaseSpace_of_lt`,
  `IsHardSphereFlowOn.totalKineticEnergy_sub_at`, `IsHardSphereFlowOn.sum_normalVel_sq_partial_le`,
  `IsHardSphereFlowOn.summable_preCollision_normalVel_sq`,
  `IsHardSphereFlowOn.totalKineticEnergy_antitone`, `IsHardSphereFlowOn.vel_norm_bound`,
  `IsHardSphereFlowOn.pos_eq_sum`, `IsHardSphereFlowOn.perm`, `IsHardSphereFlowOn.unique`.
- `IsHardSphereFlowFrom.toFlowOn`, `IsHardSphereFlowFrom.z_zero`,
  `IsHardSphereFlowFrom.strictMono_t`, `IsHardSphereFlowFrom.t_lt_T`,
  `IsHardSphereFlowFrom.mem_phaseSpace_of_lt`, `IsHardSphereFlowFrom.perm`.

## Source correspondence

Corresponds to `main.tex`, Section 2.1, together with energy/velocity bounds used in Section 3.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

section HardSphereFlow

variable {d : ℕ}

/-- Pair `p` is in contact at state `z` (`‖z.pos p.snd - z.pos p.fst‖ = 1`). -/
def inContact (z : ThreeBodyState d) (p : Pair) : Prop := ‖z.pos p.snd - z.pos p.fst‖ = 1

theorem inContact_def (z : ThreeBodyState d) (p : Pair) :
    inContact z p ↔ ‖z.pos p.snd - z.pos p.fst‖ = 1 := Iff.rfl

/-- All pairs `q ≠ p` are strictly separated at state `z`. -/
def otherPairsInterior (z : ThreeBodyState d) (p : Pair) : Prop :=
  ∀ q : Pair, q ≠ p → 1 < ‖z.pos q.snd - z.pos q.fst‖

theorem otherPairsInterior_def (z : ThreeBodyState d) (p : Pair) :
    otherPairsInterior z p ↔ ∀ q : Pair, q ≠ p → 1 < ‖z.pos q.snd - z.pos q.fst‖ := Iff.rfl

/-- If pair `p` is in contact and all other pairs are strictly separated, `z ∈ phaseSpace d`. -/
theorem mem_phaseSpace_of_inContact_otherPairsInterior {z : ThreeBodyState d} {p : Pair}
    (hc : inContact z p) (ho : otherPairsInterior z p) : z ∈ phaseSpace d :=
  mem_phaseSpace_iff_pair.mpr fun q ↦ if h : q = p then h ▸ hc.ge else (ho q h).le

/-- Uniqueness of the pair in contact when `otherPairsInterior` holds. -/
theorem eq_of_inContact_otherPairsInterior {z : ThreeBodyState d} {p q : Pair}
    (hc : inContact z p) (ho : otherPairsInterior z q) : p = q :=
  by_contra fun hne ↦ absurd hc (ho p hne).ne'

/-- A state with a pair in contact cannot lie in `phaseInterior d`. -/
theorem not_mem_phaseInterior_of_inContact {z : ThreeBodyState d} {p : Pair}
    (hc : inContact z p) : z ∉ phaseInterior d :=
  fun hz ↦ absurd hc (mem_phaseInterior_iff_pair.mp hz p).ne'

@[simp, grind =]
theorem inContact_perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (p : Pair) :
    inContact (z.perm σ) (p.mapPerm σ) ↔ inContact z p := by
  simp only [inContact_def, ThreeBodyState.perm_pos]
  rcases p.fst_snd_mapPerm σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp
  · rw [h1, h2, norm_sub_rev]; simp

@[simp, grind =]
theorem otherPairsInterior_perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (p : Pair) :
    otherPairsInterior (z.perm σ) (p.mapPerm σ) ↔ otherPairsInterior z p := by
  simp only [otherPairsInterior_def, ThreeBodyState.perm_pos]
  constructor
  · intro h q hqp
    have hq := h (q.mapPerm σ) ((Pair.mapPerm_injective σ).ne hqp)
    rcases q.fst_snd_mapPerm σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using hq
    · simpa [h1, h2, norm_sub_rev] using hq
  · intro h q hqp
    have hq' : q = (q.mapPerm σ⁻¹).mapPerm σ := by simp
    have hq := h (q.mapPerm σ⁻¹) (fun heq ↦ hqp (by rw [hq', heq]))
    have h12 := (q.mapPerm σ⁻¹).fst_snd_mapPerm σ
    rw [← hq'] at h12
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using hq
    · simpa [h1, h2, norm_sub_rev] using hq

@[simp, grind =]
theorem inContact_binaryCollision (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) (p : Pair) :
    inContact (binaryCollision r i j z) p ↔ inContact z p := by simp [inContact_def]

@[simp, grind =]
theorem otherPairsInterior_binaryCollision (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d)
    (p : Pair) : otherPairsInterior (binaryCollision r i j z) p ↔ otherPairsInterior z p := by
  simp [otherPairsInterior_def]

/-- Pre-collisional state just before the `(n + 1)`-st collision at time `t (n + 1)`. -/
def preCollisionState (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (n : ℕ) : ThreeBodyState d :=
  freeFlow (t (n + 1) - t n) (z (t n))

theorem preCollisionState_def (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (n : ℕ) :
    preCollisionState z t n = freeFlow (t (n + 1) - t n) (z (t n)) := rfl

theorem preCollisionState_perm (σ : Equiv.Perm (Fin 3)) (z : ℝ → ThreeBodyState d)
    (t : ℕ → ℝ) (n : ℕ) :
    preCollisionState (fun s ↦ (z s).perm σ) t n = (preCollisionState z t n).perm σ := by
  simp [preCollisionState_def, freeFlow_perm]

/-- Predicate expressing that `z : ℝ → ThreeBodyState d` is an `r`-inelastic hard-sphere flow
on `[0, T)` with collision times `t : ℕ → ℝ` and colliding pairs `p : ℕ → Pair`. -/
def IsHardSphereFlowOn (r : ℝ) (z : ℝ → ThreeBodyState d) (T : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) : Prop :=
  0 < T ∧ t 0 = 0 ∧ StrictMono t ∧ (∀ n, t n < T) ∧
  inContact (z 0) (p 0) ∧ otherPairsInterior (z 0) (p 0) ∧
  0 < normalVel (z 0) (p 0).fst (p 0).snd ∧
  (∀ n s, s ∈ Set.Ico (t n) (t (n + 1)) → z s = freeFlow (s - t n) (z (t n))) ∧
  (∀ n s, s ∈ Set.Ioo (t n) (t (n + 1)) → z s ∈ phaseInterior d) ∧
  (∀ n, let zPre := preCollisionState z t n;
    inContact zPre (p (n + 1)) ∧ otherPairsInterior zPre (p (n + 1)) ∧
    normalVel zPre (p (n + 1)).fst (p (n + 1)).snd < 0 ∧
    z (t (n + 1)) = binaryCollision r (p (n + 1)).fst (p (n + 1)).snd zPre)

theorem isHardSphereFlowOn_def (r : ℝ) (z : ℝ → ThreeBodyState d) (T : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) :
    IsHardSphereFlowOn r z T t p ↔
      0 < T ∧ t 0 = 0 ∧ StrictMono t ∧ (∀ n, t n < T) ∧
      inContact (z 0) (p 0) ∧ otherPairsInterior (z 0) (p 0) ∧
      0 < normalVel (z 0) (p 0).fst (p 0).snd ∧
      (∀ n s, s ∈ Set.Ico (t n) (t (n + 1)) → z s = freeFlow (s - t n) (z (t n))) ∧
      (∀ n s, s ∈ Set.Ioo (t n) (t (n + 1)) → z s ∈ phaseInterior d) ∧
      (∀ n, let zPre := preCollisionState z t n;
        inContact zPre (p (n + 1)) ∧ otherPairsInterior zPre (p (n + 1)) ∧
        normalVel zPre (p (n + 1)).fst (p (n + 1)).snd < 0 ∧
        z (t (n + 1)) = binaryCollision r (p (n + 1)).fst (p (n + 1)).snd zPre) := Iff.rfl

/-- Predicate expressing that `z : ℝ → ThreeBodyState d` is an `r`-inelastic hard-sphere flow
starting from `z₀ ∈ phaseInterior d` with first collision at `t 0 > 0`. -/
def IsHardSphereFlowFrom (r : ℝ) (z₀ : ThreeBodyState d) (z : ℝ → ThreeBodyState d)
    (T : ℝ) (t : ℕ → ℝ) (p : ℕ → Pair) : Prop :=
  z₀ ∈ phaseInterior d ∧ 0 < t 0 ∧
  (∀ s, s ∈ Set.Ico 0 (t 0) → z s = freeFlow s z₀ ∧ z s ∈ phaseInterior d) ∧
  (let zPre := freeFlow (t 0) z₀;
    inContact zPre (p 0) ∧ otherPairsInterior zPre (p 0) ∧
    normalVel zPre (p 0).fst (p 0).snd < 0 ∧
    z (t 0) = binaryCollision r (p 0).fst (p 0).snd zPre) ∧
  IsHardSphereFlowOn r (fun s ↦ z (s + t 0)) (T - t 0) (fun n ↦ t n - t 0) p

theorem isHardSphereFlowFrom_def (r : ℝ) (z₀ : ThreeBodyState d) (z : ℝ → ThreeBodyState d)
    (T : ℝ) (t : ℕ → ℝ) (p : ℕ → Pair) :
    IsHardSphereFlowFrom r z₀ z T t p ↔
      z₀ ∈ phaseInterior d ∧ 0 < t 0 ∧
      (∀ s, s ∈ Set.Ico 0 (t 0) → z s = freeFlow s z₀ ∧ z s ∈ phaseInterior d) ∧
      (let zPre := freeFlow (t 0) z₀;
        inContact zPre (p 0) ∧ otherPairsInterior zPre (p 0) ∧
        normalVel zPre (p 0).fst (p 0).snd < 0 ∧
        z (t 0) = binaryCollision r (p 0).fst (p 0).snd zPre) ∧
      IsHardSphereFlowOn r (fun s ↦ z (s + t 0)) (T - t 0) (fun n ↦ t n - t 0) p := Iff.rfl

namespace IsHardSphereFlowOn

variable {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- At every collision index `n`, `p n` is in contact at `z (t n)`. -/
theorem inContact_at (h : IsHardSphereFlowOn r z T t p) (n : ℕ) : inContact (z (t n)) (p n) := by
  cases n with
  | zero => rw [h.2.1]; exact h.2.2.2.2.1
  | succ m =>
    have hm := h.2.2.2.2.2.2.2.2.2 m
    rw [hm.2.2.2, inContact_binaryCollision]; exact hm.1

/-- At every collision index `n`, all pairs other than `p n` are strictly separated at `z (t n)`.
-/
theorem otherPairsInterior_at (h : IsHardSphereFlowOn r z T t p) (n : ℕ) :
    otherPairsInterior (z (t n)) (p n) := by
  cases n with
  | zero => rw [h.2.1]; exact h.2.2.2.2.2.1
  | succ m =>
    have hm := h.2.2.2.2.2.2.2.2.2 m
    rw [hm.2.2.2, otherPairsInterior_binaryCollision]; exact hm.2.1

/-- At every collision time `t n`, `z (t n)` belongs to `phaseSpace d`. -/
theorem mem_phaseSpace_at (h : IsHardSphereFlowOn r z T t p) (n : ℕ) : z (t n) ∈ phaseSpace d :=
  mem_phaseSpace_of_inContact_otherPairsInterior (h.inContact_at n) (h.otherPairsInterior_at n)

/-- Every post-collisional pair `p n` has strictly positive normal velocity at `z (t n)` when
`0 < r`. -/
theorem normalVel_at_pos (h : IsHardSphereFlowOn r z T t p) (hr : 0 < r) (n : ℕ) :
    0 < normalVel (z (t n)) (p n).fst (p n).snd := by
  cases n with
  | zero => rw [h.2.1]; exact h.2.2.2.2.2.2.1
  | succ m =>
    have hm := h.2.2.2.2.2.2.2.2.2 m
    rw [hm.2.2.2, binaryCollision_normalVel]
    nlinarith [hm.2.2.1, hr]

/-- Consecutive collisions involve distinct pairs when `0 < r`. -/
theorem pair_succ_ne (h : IsHardSphereFlowOn r z T t p) (hr : 0 < r) (n : ℕ) :
    p (n + 1) ≠ p n := by
  intro heq
  let z0 := z (t n)
  let q := p n
  have hc : inContact z0 q := h.inContact_at n
  have hη : 0 < normalVel z0 q.fst q.snd := h.normalVel_at_pos hr n
  have hω : ‖z0.pos q.snd - z0.pos q.fst‖ = 1 := by simpa [inContact_def] using hc
  let τ := t (n + 1) - t n
  have hτ : 0 < τ := sub_pos.mpr (h.2.2.1 (Nat.lt_succ_self n))
  have hpre : preCollisionState z t n = freeFlow τ z0 := preCollisionState_def z t n
  have hc1 : inContact (preCollisionState z t n) q := by simpa [heq] using (h.2.2.2.2.2.2.2.2.2 n).1
  have hsq : ‖(preCollisionState z t n).pos q.snd - (preCollisionState z t n).pos q.fst‖ ^ 2 =
      1 + 2 * normalVel z0 q.fst q.snd * τ + ‖z0.vel q.snd - z0.vel q.fst‖ ^ 2 * τ ^ 2 := by
    have hsub : (preCollisionState z t n).pos q.snd - (preCollisionState z t n).pos q.fst =
        (z0.pos q.snd - z0.pos q.fst) + τ • (z0.vel q.snd - z0.vel q.fst) := by
      simp only [hpre, freeFlow_pos]; module
    rw [hsub, norm_add_sq_real, norm_smul, hω, one_pow, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm, ← normalVel_eq_inner_of_norm_eq_one hω]
    ring
  have h1 : ‖(preCollisionState z t n).pos q.snd - (preCollisionState z t n).pos q.fst‖ = 1 := by
    simpa [inContact_def] using hc1
  rw [h1, one_pow] at hsq
  nlinarith [sq_nonneg ‖z0.vel q.snd - z0.vel q.fst‖, mul_pos hη hτ]

private theorem exists_Ico_of_lt {t : ℕ → ℝ} (ht0 : t 0 = 0) (htMono : StrictMono t)
    {s : ℝ} (hs0 : 0 ≤ s) : ∀ n : ℕ, s < t n → ∃ k : ℕ, s ∈ Set.Ico (t k) (t (k + 1))
  | 0, h0 => absurd (ht0 ▸ hs0) h0.not_ge
  | k + 1, hk => by
    by_cases hsk : s < t k
    · exact exists_Ico_of_lt ht0 htMono hs0 k hsk
    · exact ⟨k, not_lt.mp hsk, hk⟩

/-- At any time `0 ≤ s < t n`, the state `z s` belongs to `phaseSpace d`. -/
theorem mem_phaseSpace_of_lt (h : IsHardSphereFlowOn r z T t p) {s : ℝ} (hs0 : 0 ≤ s)
    {n : ℕ} (hsn : s < t n) : z s ∈ phaseSpace d := by
  rcases exists_Ico_of_lt h.2.1 h.2.2.1 hs0 n hsn with ⟨k, hsk0, hsk1⟩
  rcases eq_or_lt_of_le hsk0 with rfl | hsk0'
  · exact h.mem_phaseSpace_at k
  · exact phaseInterior_subset_phaseSpace (h.2.2.2.2.2.2.2.2.1 k s ⟨hsk0', hsk1⟩)

/-- Telescoping energy identity along the first `N` collisions of `IsHardSphereFlowOn`. -/
theorem totalKineticEnergy_sub_at (h : IsHardSphereFlowOn r z T t p) (N : ℕ) :
    ((1 - r ^ 2) / 4) *
        ∑ n ∈ Finset.range N,
          normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd ^ 2 =
      totalKineticEnergy (z 0) - totalKineticEnergy (z (t N)) := by
  induction N with
  | zero => simp [h.2.1]
  | succ N ih =>
    have hE : totalKineticEnergy (z (t (N + 1))) =
        totalKineticEnergy (z (t N)) - ((1 - r ^ 2) / 4) *
          normalVel (preCollisionState z t N) (p (N + 1)).fst (p (N + 1)).snd ^ 2 := by
      rw [(h.2.2.2.2.2.2.2.2.2 N).2.2.2, totalKineticEnergy_binaryCollision, preCollisionState_def,
        totalKineticEnergy_freeFlow]
    rw [Finset.sum_range_succ, mul_add, ih, hE]; ring

/-- Partial-sum energy bound on squared pre-collisional normal relative velocities for `|r| < 1`.
-/
theorem sum_normalVel_sq_partial_le (h : IsHardSphereFlowOn r z T t p) (hr : |r| < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd ^ 2 ≤
      4 * totalKineticEnergy (z 0) / (1 - r ^ 2) := by
  have hrSq : r ^ 2 < 1 := by have hlt := abs_lt.mp hr; nlinarith [hlt.1, hlt.2]
  have hpos : 0 < (1 - r ^ 2) / 4 := by linarith
  have hle : ((1 - r ^ 2) / 4) *
      ∑ n ∈ Finset.range N,
        normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd ^ 2 ≤
      totalKineticEnergy (z 0) := by
    rw [h.totalKineticEnergy_sub_at N]; linarith [totalKineticEnergy_nonneg (z (t N))]
  have hdiv := (le_div_iff₀' hpos).mpr hle
  rwa [div_div_eq_mul_div, mul_comm (totalKineticEnergy (z 0)) 4] at hdiv

/-- Summability of squared pre-collisional normal relative velocities for `|r| < 1`. -/
theorem summable_preCollision_normalVel_sq (h : IsHardSphereFlowOn r z T t p) (hr : |r| < 1) :
    Summable (fun n ↦ normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (h.sum_normalVel_sq_partial_le hr)

/-- Monotone non-increase of total kinetic energy along collision times for `r ∈ Set.Icc (-1) 1`.
-/
theorem totalKineticEnergy_antitone (h : IsHardSphereFlowOn r z T t p)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) : Antitone (fun n ↦ totalKineticEnergy (z (t n))) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [(h.2.2.2.2.2.2.2.2.2 n).2.2.2]
  calc totalKineticEnergy
        (binaryCollision r (p (n + 1)).fst (p (n + 1)).snd (preCollisionState z t n))
      ≤ totalKineticEnergy (preCollisionState z t n) :=
        totalKineticEnergy_binaryCollision_le hr _ _ _
    _ = totalKineticEnergy (z (t n)) := by rw [preCollisionState_def, totalKineticEnergy_freeFlow]

/-- Uniform bound on all particle speeds at collision times for `r ∈ Set.Icc (-1) 1`. -/
theorem vel_norm_bound (h : IsHardSphereFlowOn r z T t p) (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (n : ℕ) (i : Fin 3) : ‖(z (t n)).vel i‖ ≤ Real.sqrt (2 * totalKineticEnergy (z 0)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hterm : ‖(z (t n)).vel i‖ ^ 2 ≤ ∑ j : Fin 3, ‖(z (t n)).vel j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(z (t n)).vel j‖) (Finset.mem_univ i)
  have hmono : totalKineticEnergy (z (t n)) ≤ totalKineticEnergy (z 0) := by
    simpa [h.2.1] using h.totalKineticEnergy_antitone hr (Nat.zero_le n)
  calc ‖(z (t n)).vel i‖ ^ 2 ≤ ∑ j : Fin 3, ‖(z (t n)).vel j‖ ^ 2 := hterm
    _ = 2 * totalKineticEnergy (z (t n)) := by rw [totalKineticEnergy_def]; ring
    _ ≤ 2 * totalKineticEnergy (z 0) := by linarith

/-- Exact sum representation of particle positions at collision time `t n`. -/
theorem pos_eq_sum (h : IsHardSphereFlowOn r z T t p) (n : ℕ) (i : Fin 3) :
    (z (t n)).pos i =
      (z 0).pos i + ∑ k ∈ Finset.range n, (t (k + 1) - t k) • (z (t k)).vel i := by
  induction n with
  | zero => simp [h.2.1]
  | succ n ih =>
    have hpos : (z (t (n + 1))).pos i =
        (z (t n)).pos i + (t (n + 1) - t n) • (z (t n)).vel i := by
      rw [(h.2.2.2.2.2.2.2.2.2 n).2.2.2, binaryCollision_pos, preCollisionState_def, freeFlow_pos]
    rw [hpos, ih, Finset.sum_range_succ, add_assoc]

/-- Relabeling invariance of `IsHardSphereFlowOn` under any permutation `σ : Equiv.Perm (Fin 3)`.
-/
theorem perm (h : IsHardSphereFlowOn r z T t p) (σ : Equiv.Perm (Fin 3)) :
    IsHardSphereFlowOn r (fun s ↦ (z s).perm σ) T t (fun n ↦ (p n).mapPerm σ) := by
  rcases h with ⟨hT, ht0, htMono, htLt, hc0, ho0, hη0, hIco, hIoo, hstep⟩
  refine ⟨hT, ht0, htMono, htLt, by simpa using hc0, by simpa using ho0, by simpa using hη0,
    fun n s hs ↦ by dsimp only; rw [hIco n s hs, freeFlow_perm],
    fun n s hs ↦ by simpa using hIoo n s hs, fun n ↦ ?_⟩
  rcases hstep n with ⟨hcn, hon, hηn, hzn⟩
  refine ⟨by simpa [preCollisionState_perm] using hcn,
    by simpa [preCollisionState_perm] using hon,
    by simpa [preCollisionState_perm] using hηn, ?_⟩
  dsimp only
  rw [preCollisionState_perm, hzn]
  rcases (p (n + 1)).fst_snd_mapPerm σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, binaryCollision_perm]
  · rw [h1, h2, binaryCollision_symm r (σ.injective.ne (p (n + 1)).fst_ne_snd).symm,
      binaryCollision_perm]

private theorem unique_step {T₁ T₂ : ℝ} {z₁ z₂ : ℝ → ThreeBodyState d}
    {t₁ t₂ : ℕ → ℝ} {p₁ p₂ : ℕ → Pair}
    (h₁ : IsHardSphereFlowOn r z₁ T₁ t₁ p₁) (h₂ : IsHardSphereFlowOn r z₂ T₂ t₂ p₂)
    (hz₀ : z₁ 0 = z₂ 0) :
    ∀ n : ℕ, t₁ n = t₂ n ∧ p₁ n = p₂ n ∧ z₁ (t₁ n) = z₂ (t₂ n)
  | 0 => ⟨h₁.2.1.trans h₂.2.1.symm,
      eq_of_inContact_otherPairsInterior h₁.2.2.2.2.1 (hz₀ ▸ h₂.2.2.2.2.2.1),
      by rw [h₁.2.1, h₂.2.1]; exact hz₀⟩
  | n + 1 => by
    rcases unique_step h₁ h₂ hz₀ n with ⟨htn, _, hzn⟩
    have ht : t₁ (n + 1) = t₂ (n + 1) := by
      rcases lt_trichotomy (t₁ (n + 1)) (t₂ (n + 1)) with hlt | heq | hgt
      · exfalso
        have hmem : t₁ (n + 1) ∈ Set.Ioo (t₂ n) (t₂ (n + 1)) :=
          ⟨htn ▸ h₁.2.2.1 (Nat.lt_succ_self n), hlt⟩
        have hint : z₂ (t₁ (n + 1)) ∈ phaseInterior d :=
          h₂.2.2.2.2.2.2.2.2.1 n (t₁ (n + 1)) hmem
        have heqFlow : z₂ (t₁ (n + 1)) = preCollisionState z₁ t₁ n := by
          rw [h₂.2.2.2.2.2.2.2.1 n (t₁ (n + 1)) ⟨hmem.1.le, hmem.2⟩, ← hzn, ← htn]; rfl
        exact not_mem_phaseInterior_of_inContact (h₁.2.2.2.2.2.2.2.2.2 n).1 (heqFlow ▸ hint)
      · exact heq
      · exfalso
        have hmem : t₂ (n + 1) ∈ Set.Ioo (t₁ n) (t₁ (n + 1)) :=
          ⟨htn.symm ▸ h₂.2.2.1 (Nat.lt_succ_self n), hgt⟩
        have hint : z₁ (t₂ (n + 1)) ∈ phaseInterior d :=
          h₁.2.2.2.2.2.2.2.2.1 n (t₂ (n + 1)) hmem
        have heqFlow : z₁ (t₂ (n + 1)) = preCollisionState z₂ t₂ n := by
          rw [h₁.2.2.2.2.2.2.2.1 n (t₂ (n + 1)) ⟨hmem.1.le, hmem.2⟩, hzn, htn]; rfl
        exact not_mem_phaseInterior_of_inContact (h₂.2.2.2.2.2.2.2.2.2 n).1 (heqFlow ▸ hint)
    have hpre : preCollisionState z₁ t₁ n = preCollisionState z₂ t₂ n := by
      rw [preCollisionState_def, preCollisionState_def, ht, hzn, htn]
    have hs1 := h₁.2.2.2.2.2.2.2.2.2 n
    have hs2 := h₂.2.2.2.2.2.2.2.2.2 n
    have hp : p₁ (n + 1) = p₂ (n + 1) :=
      eq_of_inContact_otherPairsInterior hs1.1 (hpre ▸ hs2.2.1)
    exact ⟨ht, hp, by rw [hs1.2.2.2, hs2.2.2.2, hp, hpre]⟩

/-- Uniqueness of collision times, colliding pairs, and states prior to the collision-time
supremum for two `IsHardSphereFlowOn` trajectories with `z₁ 0 = z₂ 0`. -/
theorem unique {T₁ T₂ : ℝ} {z₁ z₂ : ℝ → ThreeBodyState d} {t₁ t₂ : ℕ → ℝ} {p₁ p₂ : ℕ → Pair}
    (h₁ : IsHardSphereFlowOn r z₁ T₁ t₁ p₁) (h₂ : IsHardSphereFlowOn r z₂ T₂ t₂ p₂)
    (hz₀ : z₁ 0 = z₂ 0) :
    (∀ n, t₁ n = t₂ n) ∧ (∀ n, p₁ n = p₂ n) ∧
      (∀ s, 0 ≤ s → (∃ n, s < t₁ n) → z₁ s = z₂ s) := by
  have hall := unique_step h₁ h₂ hz₀
  refine ⟨fun n ↦ (hall n).1, fun n ↦ (hall n).2.1, fun s hs0 ⟨n, hsn⟩ ↦ ?_⟩
  rcases exists_Ico_of_lt h₁.2.1 h₁.2.2.1 hs0 n hsn with ⟨k, hsk0, hsk1⟩
  have h1 := h₁.2.2.2.2.2.2.2.1 k s ⟨hsk0, hsk1⟩
  have h2 := h₂.2.2.2.2.2.2.2.1 k s ⟨(hall k).1 ▸ hsk0, (hall (k + 1)).1 ▸ hsk1⟩
  rw [h1, h2, (hall k).2.2, (hall k).1]

end IsHardSphereFlowOn

namespace IsHardSphereFlowFrom

variable {r T : ℝ} {z₀ : ThreeBodyState d} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Extracts the shifted post-collisional `IsHardSphereFlowOn` trajectory starting at `t 0`. -/
theorem toFlowOn (h : IsHardSphereFlowFrom r z₀ z T t p) :
    IsHardSphereFlowOn r (fun s ↦ z (s + t 0)) (T - t 0) (fun n ↦ t n - t 0) p := h.2.2.2.2

/-- Initial state `z 0 = z₀` for `IsHardSphereFlowFrom`. -/
theorem z_zero (h : IsHardSphereFlowFrom r z₀ z T t p) : z 0 = z₀ := by
  simpa using (h.2.2.1 0 ⟨le_rfl, h.2.1⟩).1

/-- Strict monotonicity of the collision-time sequence `t` for `IsHardSphereFlowFrom`. -/
theorem strictMono_t (h : IsHardSphereFlowFrom r z₀ z T t p) : StrictMono t :=
  fun _ _ hmn ↦ by linarith [h.toFlowOn.2.2.1 hmn]

/-- Every collision time satisfies `t n < T` for `IsHardSphereFlowFrom`. -/
theorem t_lt_T (h : IsHardSphereFlowFrom r z₀ z T t p) (n : ℕ) : t n < T := by
  linarith [h.toFlowOn.2.2.2.1 n]

/-- Phase-space membership for `IsHardSphereFlowFrom` at any `0 ≤ s < t n`. -/
theorem mem_phaseSpace_of_lt (h : IsHardSphereFlowFrom r z₀ z T t p) {s : ℝ} (hs0 : 0 ≤ s)
    {n : ℕ} (hsn : s < t n) : z s ∈ phaseSpace d := by
  by_cases hst0 : s < t 0
  · exact phaseInterior_subset_phaseSpace (h.2.2.1 s ⟨hs0, hst0⟩).2
  · have hmem := h.toFlowOn.mem_phaseSpace_of_lt (sub_nonneg.mpr (not_lt.mp hst0))
      (sub_lt_sub_right hsn (t 0))
    simpa [sub_add_cancel] using hmem

/-- Relabeling invariance of `IsHardSphereFlowFrom` under `σ : Equiv.Perm (Fin 3)`. -/
theorem perm (h : IsHardSphereFlowFrom r z₀ z T t p) (σ : Equiv.Perm (Fin 3)) :
    IsHardSphereFlowFrom r (z₀.perm σ) (fun s ↦ (z s).perm σ) T t (fun n ↦ (p n).mapPerm σ) := by
  rcases h with ⟨hz₀, ht0, hIco, ⟨hc0, ho0, hη0, hzt0⟩, hflow⟩
  refine ⟨(perm_mem_phaseInterior_iff σ z₀).mpr hz₀, ht0,
    fun s hs ↦ ⟨by dsimp only; rw [(hIco s hs).1, freeFlow_perm], by simpa using (hIco s hs).2⟩,
    ⟨by simpa [freeFlow_perm] using hc0, by simpa [freeFlow_perm] using ho0,
      by simpa [freeFlow_perm] using hη0, ?_⟩,
    hflow.perm σ⟩
  dsimp only
  rw [hzt0, freeFlow_perm]
  rcases (p 0).fst_snd_mapPerm σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, binaryCollision_perm]
  · rw [h1, h2, binaryCollision_symm r (σ.injective.ne (p 0).fst_ne_snd).symm, binaryCollision_perm]

end IsHardSphereFlowFrom

end HardSphereFlow

end Papers.arxiv_2402_13803
