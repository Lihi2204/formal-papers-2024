module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v2), https://arxiv.org/abs/2406.07425v2, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.Defs

/-!
# Shared Definitions and Helpers for Section 3 Third-Order Links

This module provides the shared equation templates, recursion-operator templates, linear
potentialisation link, and second-order jet calculus lemmas used across the Section 3 subcases of
`arXiv:2406.07425v2` under standard Lean axioms:

- `fnThirdOrderG1RHS`: the general Case 1 third-order fully-nonlinear equation (3.1);
- `negPowVxxRHS`, `powerDiffOp`, and `genThirdOrder`: shared second-order, first-order
  differential operator, and third-order symmetry templates for Subcases 1.2, 1.3a–c, and Case 2;
- `linear_potentialisation_link`, `negPowVxx_jet_nhds`, `negPowVxx_derivs2`,
  `negPowVxx0_flow_deriv`, `negPowVxx_deriv3`, `negPowVxx_genThirdOrder_res`,
  `negPowVxx_powerDiffOp_comm`, `negPowVxx0_genThirdOrder_symm`, and `negPowVxx0_constOp_recOp`.

## Main declarations

- `Papers.arxiv_2406_07425.fnThirdOrderG1RHS`
- `Papers.arxiv_2406_07425.negPowVxxRHS`, `Papers.arxiv_2406_07425.powerDiffOp`,
  `Papers.arxiv_2406_07425.genThirdOrder`
- `Papers.arxiv_2406_07425.linear_potentialisation_link`
- `Papers.arxiv_2406_07425.negPowVxx_jet_nhds`, `Papers.arxiv_2406_07425.negPowVxx_derivs2`,
  `Papers.arxiv_2406_07425.negPowVxx0_flow_deriv`, `Papers.arxiv_2406_07425.negPowVxx_deriv3`,
  `Papers.arxiv_2406_07425.negPowVxx_genThirdOrder_res`,
  `Papers.arxiv_2406_07425.negPowVxx_powerDiffOp_comm`,
  `Papers.arxiv_2406_07425.negPowVxx0_genThirdOrder_symm`,
  `Papers.arxiv_2406_07425.negPowVxx0_constOp_recOp`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 3 (lines 719–1035):
  Case 1 (`\label{FN-3rd-order-G1}`, eq. (3.1)) and the common `-v_x^p / v_{xx}` second-order
  and third-order symmetry reduction machinery for Subcases 1.2, 1.3a–c, and Case 2.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 errata in Subcase 1.3b
and Case 2.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology

/-! ### Private derivative utilities -/

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  exact heq ▸ hd ▸ hf

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (k : ℕ) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hk : (k : ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr hk) x).hasDerivAt

private theorem hasDerivAt_0 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h0 : (0 : ℕ∞) < n) (s : ℝ) : HasDerivAt f (deriv f s) s := by
  have h := hasDerivAt_iteratedDeriv 0 hf h0 s
  simpa using h

private theorem hasDerivAt_1 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h1 : (1 : ℕ∞) < n) (s : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  have h := hasDerivAt_iteratedDeriv 1 hf h1 s
  simpa using h

private theorem hasDerivAt_pow' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (k : ℕ) :
    HasDerivAt (fun s ↦ f s ^ k) ((k : ℝ) * f x ^ (k - 1) * f') x :=
  hf.pow k

private theorem hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * f') x := by
  convert hf.pow 2 using 1
  simp only [Nat.cast_ofNat]
  ring

private theorem hasDerivAt_cube' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f x ^ 2 * f') x := by
  convert hf.pow 3 using 1

private theorem hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ f s + g s) (f' + g') x :=
  hf.add hg

private theorem hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') x :=
  hf.sub hg

private theorem hasDerivAt_neg' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ -f s) (-f') x :=
  hf.neg

private theorem hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g x + f x * g') x :=
  hf.mul hg

private theorem hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hgx : g x ≠ 0) :
    HasDerivAt (fun s ↦ f s / g s) ((f' * g x - f x * g') / g x ^ 2) x :=
  hf.div hg hgx

private theorem iteratedDeriv_two_eq_of_eventually {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h1 : ∀ᶠ s in 𝓝 x, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' f'' x) :
    iteratedDeriv 2 f x = f'' := by
  have heq : deriv f =ᶠ[𝓝 x] f' := h1.mono fun _ hs ↦ hs.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  exact h2.deriv

private theorem hasDerivAt_mul_pow_pred {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (k : ℕ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ c * (k : ℝ) * f s ^ (k - 1))
      (c * (k : ℝ) * ((k : ℝ) - 1) * f x ^ (k - 2) * f') x := by
  refine hasDerivAt_of_eq ((hasDerivAt_pow' hf (k - 1)).const_mul (c * (k : ℝ))) (fun _ ↦ rfl) ?_
  have hkm : k - 1 - 1 = k - 2 := by omega
  rw [hkm]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

/-! ### General Case 1 equation and shared templates -/

/-- Right-hand side of the general Case 1 third-order fully-nonlinear evolution equation (3.1):
$u_t = \frac{u_{xx}^3}{u_{xxx}^2}(\lambda_1 + \lambda_2 u_{xx})^3$. -/
noncomputable def fnThirdOrderG1RHS (lam1 lam2 : ℝ) (_x _u₀ _u₁ u₂ u₃ : ℝ) : ℝ :=
  u₂ ^ 3 / u₃ ^ 2 * (lam1 + lam2 * u₂) ^ 3

theorem fnThirdOrderG1RHS_def (lam1 lam2 : ℝ) :
    fnThirdOrderG1RHS lam1 lam2 =
      fun _x _u₀ _u₁ u₂ u₃ ↦ u₂ ^ 3 / u₃ ^ 2 * (lam1 + lam2 * u₂) ^ 3 := by
  rfl

@[simp, grind =]
theorem fnThirdOrderG1RHS_apply (lam1 lam2 x u₀ u₁ u₂ u₃ : ℝ) :
    fnThirdOrderG1RHS lam1 lam2 x u₀ u₁ u₂ u₃ =
      u₂ ^ 3 / u₃ ^ 2 * (lam1 + lam2 * u₂) ^ 3 := by
  rfl

/-- Shared second-order fully-nonlinear evolution right-hand side $-v_x^p / v_{xx}$. -/
noncomputable def negPowVxxRHS (p : ℕ) (_v₀ v₁ v₂ : ℝ) : ℝ :=
  -v₁ ^ p / v₂

theorem negPowVxxRHS_def (p : ℕ) :
    negPowVxxRHS p = fun _v₀ v₁ v₂ ↦ -v₁ ^ p / v₂ := by
  rfl

@[simp, grind =]
theorem negPowVxxRHS_apply (p : ℕ) (v₀ v₁ v₂ : ℝ) :
    negPowVxxRHS p v₀ v₁ v₂ = -v₁ ^ p / v₂ := by
  rfl

/-- Shared first-order differential operator template
$\frac{a v_x^q}{v_{xx}} D_x + b v_x^r$. -/
noncomputable def powerDiffOp (a : ℝ) (q : ℕ) (b : ℝ) (r : ℕ) : FirstOrderDiffOp where
  g1 _v₀ v₁ v₂ := a * v₁ ^ q / v₂
  g0 _v₀ v₁ _v₂ := b * v₁ ^ r

@[simp, grind =]
theorem powerDiffOp_g1 (a : ℝ) (q : ℕ) (b : ℝ) (r : ℕ) :
    (powerDiffOp a q b r).g1 = fun _v₀ v₁ v₂ ↦ a * v₁ ^ q / v₂ := by
  rfl

@[simp, grind =]
theorem powerDiffOp_g0 (a : ℝ) (q : ℕ) (b : ℝ) (r : ℕ) :
    (powerDiffOp a q b r).g0 = fun _v₀ v₁ _v₂ ↦ b * v₁ ^ r := by
  rfl

/-- Shared third-order Lie-Bäcklund generator template
$\alpha v_x^m v_{xxx}/v_{xx}^3 + \beta v_x^{m-1}/v_{xx} + \delta x$. -/
noncomputable def genThirdOrder (α β δ : ℝ) (m : ℕ) (x _v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  α * v₁ ^ m * v₃ / v₂ ^ 3 + β * v₁ ^ (m - 1) / v₂ + δ * x

theorem genThirdOrder_def (α β δ : ℝ) (m : ℕ) :
    genThirdOrder α β δ m =
      fun x _v₀ v₁ v₂ v₃ ↦ α * v₁ ^ m * v₃ / v₂ ^ 3 + β * v₁ ^ (m - 1) / v₂ + δ * x := by
  rfl

@[simp, grind =]
theorem genThirdOrder_apply (α β δ : ℝ) (m : ℕ) (x v₀ v₁ v₂ v₃ : ℝ) :
    genThirdOrder α β δ m x v₀ v₁ v₂ v₃ =
      α * v₁ ^ m * v₃ / v₂ ^ 3 + β * v₁ ^ (m - 1) / v₂ + δ * x := by
  rfl

/-! ### Linear potentialisation and `-v_x^p / v_{xx}` calculus lemmas -/

/-- Neighborhood `HasDerivAt` and nonvanishing bundle for `evalSecondOrder (negPowVxxRHS p) v`
along a $C^4$ profile $v$ near a point $x$ where $v_{xx}(x) \ne 0$. -/
theorem negPowVxx_jet_nhds (p : ℕ) {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) {x : ℝ}
    (hv2 : iteratedDeriv 2 v x ≠ 0) :
    (∀ s, HasDerivAt v (deriv v s) s) ∧
    (∀ s, HasDerivAt (deriv v) (iteratedDeriv 2 v s) s) ∧
    (∀ s, HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v s) s) ∧
    (∀ s, HasDerivAt (iteratedDeriv 3 v) (iteratedDeriv 4 v s) s) ∧
    (∀ᶠ s in 𝓝 x, iteratedDeriv 2 v s ≠ 0) ∧
    (∀ᶠ s in 𝓝 x, HasDerivAt (evalSecondOrder (negPowVxxRHS p) v)
      (-(p : ℝ) * deriv v s ^ (p - 1) +
        deriv v s ^ p * iteratedDeriv 3 v s / iteratedDeriv 2 v s ^ 2) s) := by
  have hv₀ := hasDerivAt_0 hv (by norm_num)
  have hv₁ := hasDerivAt_1 hv (by norm_num)
  have hv₂ := hasDerivAt_iteratedDeriv 2 hv (by norm_num)
  have hv₃ := hasDerivAt_iteratedDeriv 3 hv (by norm_num)
  have hv₂_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 2 v s ≠ 0 :=
    (hv₂ x).continuousAt.eventually (isOpen_ne.mem_nhds hv2)
  refine ⟨hv₀, hv₁, hv₂, hv₃, hv₂_ev, ?_⟩
  filter_upwards [hv₂_ev] with s h2s
  exact hasDerivAt_of_eq (hasDerivAt_div' (hasDerivAt_neg' (hasDerivAt_pow' (hv₁ s) p))
    (hv₂ s) h2s)
    (fun _ ↦ by simp only [evalSecondOrder_apply, negPowVxxRHS_apply])
    (by field_simp [h2s]; ring)

/-- General linear potentialisation link $v_x = c u_{xx}$ connecting a third-order evolution
equation $u_t = \gamma u_{xx}^m / u_{xxx}^2$ with
$v_t = \alpha v_x^m v_{xxx} / v_{xx}^3 + \beta v_x^{m-1} / v_{xx}$. -/
theorem linear_potentialisation_link {c α β γ x : ℝ} {m : ℕ}
    {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hc : c ≠ 0) (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s = c * iteratedDeriv 2 u s)
    (hu3 : iteratedDeriv 3 u x ≠ 0)
    (hcoeff : α * c ^ m * c = c ^ 4 * (-2 * γ) ∧ β * c ^ (m - 1) = c ^ 2 * (γ * (m : ℝ))) :
    deriv (evalThirdOrder (fun _ _ v₁ v₂ v₃ ↦
        α * v₁ ^ m * v₃ / v₂ ^ 3 + β * v₁ ^ (m - 1) / v₂) v) x =
      c * iteratedDeriv 2 (evalThirdOrder (fun _ _ _ u₂ u₃ ↦ γ * u₂ ^ m / u₃ ^ 2) u) x := by
  let u₂ := iteratedDeriv 2 u
  let u₃ := iteratedDeriv 3 u
  let u₄ := iteratedDeriv 4 u
  have hu₂ := hasDerivAt_iteratedDeriv 2 hu (by norm_num)
  have hu₃ := hasDerivAt_iteratedDeriv 3 hu (by norm_num)
  have hu3_ev : ∀ᶠ s in 𝓝 x, u₃ s ≠ 0 := (hu₃ x).continuousAt.eventually (isOpen_ne.mem_nhds hu3)
  have hv₁_ev : ∀ᶠ s in 𝓝 x, deriv v s = c * u₂ s := (hU.eventually_mem hxU).mono hlink
  have hv₂_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 2 v s = c * u₃ s := by
    filter_upwards [eventually_eventually_nhds.mpr hv₁_ev] with s hs1
    have h1 : ∀ᶠ t in 𝓝 s, HasDerivAt v (c * u₂ t) t := hs1.mono fun t ht ↦ by
      have hd := hasDerivAt_0 hv (by norm_num) t
      rwa [ht] at hd
    exact iteratedDeriv_two_eq_of_eventually h1 ((hu₂ s).const_mul c)
  have hv₃_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 3 v s = c * u₄ s := by
    filter_upwards [eventually_eventually_nhds.mpr hv₂_ev] with s hs2
    have heq : iteratedDeriv 2 v =ᶠ[𝓝 s] fun t ↦ c * u₃ t := hs2
    rw [iteratedDeriv_succ (n := 2), heq.deriv_eq, ((hu₃ s).const_mul c).deriv]
  have hc1 : α * c ^ m * c / c ^ 3 = c * (-2 * γ) := by rw [hcoeff.1]; field_simp [hc]
  have hc2 : β * c ^ (m - 1) / c = c * (γ * (m : ℝ)) := by rw [hcoeff.2]; field_simp [hc]
  let g : ℝ → ℝ := fun s ↦
    -2 * γ * u₂ s ^ m * u₄ s / u₃ s ^ 3 + γ * (m : ℝ) * u₂ s ^ (m - 1) / u₃ s
  have hlhs_ev : evalThirdOrder (fun _ _ v₁ v₂ v₃ ↦
      α * v₁ ^ m * v₃ / v₂ ^ 3 + β * v₁ ^ (m - 1) / v₂) v =ᶠ[𝓝 x] fun s ↦ c * g s := by
    filter_upwards [hv₁_ev, hv₂_ev, hv₃_ev, hu3_ev] with s hv1 hv2 hv3 _
    simp only [evalThirdOrder_apply, hv1, hv2, hv3, g, mul_pow]
    have h1 : α * (c ^ m * u₂ s ^ m) * (c * u₄ s) / (c ^ 3 * u₃ s ^ 3) =
        (α * c ^ m * c / c ^ 3) * (u₂ s ^ m * u₄ s / u₃ s ^ 3) := by ring
    have h2 : β * (c ^ (m - 1) * u₂ s ^ (m - 1)) / (c * u₃ s) =
        (β * c ^ (m - 1) / c) * (u₂ s ^ (m - 1) / u₃ s) := by ring
    rw [h1, h2, hc1, hc2]
    ring
  have hd1U_ev : (fun s ↦
      deriv (evalThirdOrder (fun _ _ _ u₂ u₃ ↦ γ * u₂ ^ m / u₃ ^ 2) u) s) =ᶠ[𝓝 x] g := by
    filter_upwards [hu3_ev] with s h3
    have hd := hasDerivAt_div' ((hasDerivAt_pow' (hu₂ s) m).const_mul γ)
      (hasDerivAt_sq' (hu₃ s)) (pow_ne_zero 2 h3)
    exact (hasDerivAt_of_eq hd (fun _ ↦ by simp only [evalThirdOrder_apply])
      (by dsimp [g, u₂, u₃, u₄]; field_simp [h3]; ring)).deriv
  rw [hlhs_ev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one, hd1U_ev.deriv_eq,
    deriv_const_mul_field]

/-- Partial derivatives and first two evolutionary spatial derivatives for `negPowVxxRHS p`. -/
theorem negPowVxx_derivs2 (p : ℕ) {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) {x : ℝ}
    (hv2 : iteratedDeriv 2 v x ≠ 0) :
    partialU (negPowVxxRHS p) (v x) (deriv v x) (iteratedDeriv 2 v x) = 0 ∧
    partialUx (negPowVxxRHS p) (v x) (deriv v x) (iteratedDeriv 2 v x) =
      -(p : ℝ) * deriv v x ^ (p - 1) / iteratedDeriv 2 v x ∧
    partialUxx (negPowVxxRHS p) (v x) (deriv v x) (iteratedDeriv 2 v x) =
      deriv v x ^ p / iteratedDeriv 2 v x ^ 2 ∧
    deriv (evalSecondOrder (negPowVxxRHS p) v) x =
      -(p : ℝ) * deriv v x ^ (p - 1) +
        deriv v x ^ p * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2 ∧
    iteratedDeriv 2 (evalSecondOrder (negPowVxxRHS p) v) x =
      -(p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 2 v x +
        ((p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x +
          deriv v x ^ p * iteratedDeriv 4 v x) / iteratedDeriv 2 v x ^ 2 -
        2 * deriv v x ^ p * iteratedDeriv 3 v x ^ 2 / iteratedDeriv 2 v x ^ 3 := by
  obtain ⟨_, hv₁, hv₂d, hv₃d, _, hd1F_ev⟩ := negPowVxx_jet_nhds p hv hv2
  have hp0 : partialU (negPowVxxRHS p) (v x) (deriv v x) (iteratedDeriv 2 v x) = 0 := by
    simp [negPowVxxRHS_apply]
  have hp1 : partialUx (negPowVxxRHS p) (v x) (deriv v x) (iteratedDeriv 2 v x) =
      -(p : ℝ) * deriv v x ^ (p - 1) / iteratedDeriv 2 v x := by
    rw [partialUx_apply]
    exact (hasDerivAt_of_eq
      ((hasDerivAt_neg' (hasDerivAt_pow' (hasDerivAt_id (deriv v x)) p)).div_const
        (iteratedDeriv 2 v x))
      (fun _ ↦ by simp only [negPowVxxRHS_apply]; rfl) (by simp only [id_eq]; ring)).deriv
  have hp2 : partialUxx (negPowVxxRHS p) (v x) (deriv v x) (iteratedDeriv 2 v x) =
      deriv v x ^ p / iteratedDeriv 2 v x ^ 2 := by
    rw [partialUxx_apply]
    exact (hasDerivAt_of_eq (hasDerivAt_div' (hasDerivAt_const (iteratedDeriv 2 v x)
        (-deriv v x ^ p)) (hasDerivAt_id (iteratedDeriv 2 v x)) hv2)
      (fun _ ↦ by simp only [negPowVxxRHS_apply]; rfl)
      (by simp only [id_eq]; field_simp [hv2]; ring)).deriv
  let d2F := -(p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 2 v x +
    ((p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x +
      deriv v x ^ p * iteratedDeriv 4 v x) / iteratedDeriv 2 v x ^ 2 -
    2 * deriv v x ^ p * iteratedDeriv 3 v x ^ 2 / iteratedDeriv 2 v x ^ 3
  have hd2F : HasDerivAt (fun s ↦ -(p : ℝ) * deriv v s ^ (p - 1) +
      deriv v s ^ p * iteratedDeriv 3 v s / iteratedDeriv 2 v s ^ 2) d2F x := by
    have ha := (hasDerivAt_pow' (hv₁ x) (p - 1)).const_mul (-(p : ℝ))
    have hb := hasDerivAt_div' (hasDerivAt_mul' (hasDerivAt_pow' (hv₁ x) p) (hv₃d x))
      (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv2)
    refine hasDerivAt_of_eq (hasDerivAt_add' ha hb) (fun _ ↦ rfl) ?_
    dsimp [d2F]
    rcases p with _ | _ | p
    · simp; field_simp [hv2]
    · simp; field_simp [hv2]
    · simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, Nat.cast_add]
      field_simp [hv2]; ring
  exact ⟨hp0, hp1, hp2, (hd1F_ev.self_of_nhds).deriv,
    iteratedDeriv_two_eq_of_eventually hd1F_ev hd2F⟩

/-- First spatial derivative of `evalSecondOrder (negPowVxxRHS 0) v`. -/
theorem negPowVxx0_flow_deriv {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) {x : ℝ}
    (hv2 : iteratedDeriv 2 v x ≠ 0) :
    HasDerivAt (evalSecondOrder (negPowVxxRHS 0) v)
      (iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2) x :=
  hasDerivAt_of_eq (hasDerivAt_div' (hasDerivAt_const x (-1 : ℝ))
      (hasDerivAt_iteratedDeriv 2 hv (by norm_num) x) hv2)
    (fun _ ↦ by simp [evalSecondOrder_apply, negPowVxxRHS_apply])
    (by field_simp [hv2]; ring)

/-- Third spatial derivative of `evalSecondOrder (negPowVxxRHS p) v` on a $C^5$ profile. -/
theorem negPowVxx_deriv3 (p : ℕ) {v : ℝ → ℝ} (hv : ContDiff ℝ 5 v) {x : ℝ}
    (hv2 : iteratedDeriv 2 v x ≠ 0) :
    iteratedDeriv 3 (evalSecondOrder (negPowVxxRHS p) v) x =
      -(p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2) * deriv v x ^ (p - 3) * iteratedDeriv 2 v x ^ 2 -
        (p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 3 v x +
        (((p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 2 v x ^ 2 *
            iteratedDeriv 3 v x +
          (p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 3 v x ^ 2 +
          2 * (p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 4 v x +
          deriv v x ^ p * iteratedDeriv 5 v x) * iteratedDeriv 2 v x ^ 2 -
          ((p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x +
            deriv v x ^ p * iteratedDeriv 4 v x) *
          (2 * iteratedDeriv 2 v x * iteratedDeriv 3 v x)) / (iteratedDeriv 2 v x ^ 2) ^ 2 -
        (((2 * (p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x ^ 2 +
            4 * deriv v x ^ p * iteratedDeriv 3 v x * iteratedDeriv 4 v x) *
          iteratedDeriv 2 v x ^ 3 -
          2 * deriv v x ^ p * iteratedDeriv 3 v x ^ 2 *
            (3 * iteratedDeriv 2 v x ^ 2 * iteratedDeriv 3 v x)) /
          (iteratedDeriv 2 v x ^ 3) ^ 2) := by
  have hv4 : ContDiff ℝ 4 v := hv.of_le (by norm_num)
  obtain ⟨_, hv₁, hv₂d, hv₃d, hv₂_ev, _⟩ := negPowVxx_jet_nhds p hv4 hv2
  have hv₄d := hasDerivAt_iteratedDeriv 4 hv (by norm_num)
  let d2F : ℝ → ℝ := fun s ↦
    -(p : ℝ) * ((p : ℝ) - 1) * deriv v s ^ (p - 2) * iteratedDeriv 2 v s +
      ((p : ℝ) * deriv v s ^ (p - 1) * iteratedDeriv 2 v s * iteratedDeriv 3 v s +
        deriv v s ^ p * iteratedDeriv 4 v s) / iteratedDeriv 2 v s ^ 2 -
      2 * deriv v s ^ p * iteratedDeriv 3 v s ^ 2 / iteratedDeriv 2 v s ^ 3
  have hd2F_ev : iteratedDeriv 2 (evalSecondOrder (negPowVxxRHS p) v) =ᶠ[𝓝 x] d2F :=
    hv₂_ev.mono fun s h2s ↦ (negPowVxx_derivs2 p hv4 h2s).2.2.2.2
  have ha := hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ x) (p - 2)).const_mul
    (-(p : ℝ) * ((p : ℝ) - 1))) (hv₂d x)
  have hbNum := hasDerivAt_add'
    (hasDerivAt_mul' (hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ x) (p - 1)).const_mul (p : ℝ))
      (hv₂d x)) (hv₃d x))
    (hasDerivAt_mul' (hasDerivAt_pow' (hv₁ x) p) (hv₄d x))
  have hb := hasDerivAt_div' hbNum (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv2)
  have hcNum := hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ x) p).const_mul 2)
    (hasDerivAt_sq' (hv₃d x))
  have hc := hasDerivAt_div' hcNum (hasDerivAt_cube' (hv₂d x)) (pow_ne_zero 3 hv2)
  have hd3F := hasDerivAt_sub' (hasDerivAt_add' ha hb) hc
  rw [iteratedDeriv_succ (n := 2), hd2F_ev.deriv_eq, hd3F.deriv]
  rcases p with _ | _ | p
  · simp; ring
  · simp; ring
  · simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, Nat.cast_add]
    ring

/-- Explicit expansion of `lieBacklundResidual (negPowVxxRHS p) (genThirdOrder α β δ m) v x`
valid uniformly for all `p, m : ℕ` and `v₂ x ≠ 0`. -/
theorem negPowVxx_genThirdOrder_res (p m : ℕ) (α β δ : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 5 v) {x : ℝ} (hv2 : iteratedDeriv 2 v x ≠ 0) :
    let v₁ := deriv v x; let v₂ := iteratedDeriv 2 v x; let v₃ := iteratedDeriv 3 v x
    let v₄ := iteratedDeriv 4 v x; let v₅ := iteratedDeriv 5 v x
    let d1F := -(p : ℝ) * v₁ ^ (p - 1) + v₁ ^ p * v₃ / v₂ ^ 2
    let d2F := -(p : ℝ) * ((p : ℝ) - 1) * v₁ ^ (p - 2) * v₂ +
      ((p : ℝ) * v₁ ^ (p - 1) * v₂ * v₃ + v₁ ^ p * v₄) / v₂ ^ 2 -
      2 * v₁ ^ p * v₃ ^ 2 / v₂ ^ 3
    let d3F := iteratedDeriv 3 (evalSecondOrder (negPowVxxRHS p) v) x
    let n1 := α * ((m : ℝ) * v₁ ^ (m - 1) * v₂ * v₃ + v₁ ^ m * v₄)
    let dn1 := α * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * v₁ ^ (m - 2) * v₂ ^ 2 * v₃ +
      (m : ℝ) * v₁ ^ (m - 1) * v₃ ^ 2 +
      2 * (m : ℝ) * v₁ ^ (m - 1) * v₂ * v₄ + v₁ ^ m * v₅)
    let n2 := 3 * α * v₁ ^ m * v₃ ^ 2
    let dn2 := 3 * α * ((m : ℝ) * v₁ ^ (m - 1) * v₂ * v₃ ^ 2 + 2 * v₁ ^ m * v₃ * v₄)
    let n4 := β * v₁ ^ (m - 1) * v₃
    let dn4 := β * (((m - 1 : ℕ) : ℝ) * v₁ ^ (m - 2) * v₂ * v₃ + v₁ ^ (m - 1) * v₄)
    let d1η := n1 / v₂ ^ 3 - n2 / v₂ ^ 4 + β * ((m - 1 : ℕ) : ℝ) * v₁ ^ (m - 2) -
      n4 / v₂ ^ 2 + δ
    let d2η := (dn1 * v₂ ^ 3 - n1 * (3 * v₂ ^ 2 * v₃)) / (v₂ ^ 3) ^ 2 -
      (dn2 * v₂ ^ 4 - n2 * (4 * v₂ ^ 3 * v₃)) / (v₂ ^ 4) ^ 2 +
      β * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * v₁ ^ (m - 3) * v₂ -
      (dn4 * v₂ ^ 2 - n4 * (2 * v₂ * v₃)) / (v₂ ^ 2) ^ 2
    lieBacklundResidual (negPowVxxRHS p) (genThirdOrder α β δ m) v x =
      (α * (m : ℝ) * v₁ ^ (m - 1) * v₃ / v₂ ^ 3 +
        β * ((m - 1 : ℕ) : ℝ) * v₁ ^ (m - 2) / v₂) * d1F +
      (-3 * α * v₁ ^ m * v₃ / v₂ ^ 4 - β * v₁ ^ (m - 1) / v₂ ^ 2) * d2F +
      (α * v₁ ^ m / v₂ ^ 3) * d3F -
      ((-(p : ℝ) * v₁ ^ (p - 1) / v₂) * d1η + (v₁ ^ p / v₂ ^ 2) * d2η) := by
  have hv4 : ContDiff ℝ 4 v := hv.of_le (by norm_num)
  obtain ⟨hp0, hp1, hp2, hd1F, hd2F⟩ := negPowVxx_derivs2 p hv4 hv2
  obtain ⟨_, hv₁, hv₂d, hv₃d, hv₂_ev, _⟩ := negPowVxx_jet_nhds p hv4 hv2
  have hv₄d := hasDerivAt_iteratedDeriv 4 hv (by norm_num)
  have hm_sub : m - 1 - 1 = m - 2 := by omega
  have hpη0 : deriv (fun w ↦ genThirdOrder α β δ m x w (deriv v x) (iteratedDeriv 2 v x)
      (iteratedDeriv 3 v x)) (v x) = 0 := by
    simp [genThirdOrder_apply]
  have hpη1 : deriv (fun w ↦ genThirdOrder α β δ m x (v x) w (iteratedDeriv 2 v x)
      (iteratedDeriv 3 v x)) (deriv v x) =
      α * (m : ℝ) * deriv v x ^ (m - 1) * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 3 +
        β * ((m - 1 : ℕ) : ℝ) * deriv v x ^ (m - 2) / iteratedDeriv 2 v x := by
    have ha := (((hasDerivAt_pow' (hasDerivAt_id (deriv v x)) m).const_mul α).mul_const
      (iteratedDeriv 3 v x)).div_const (iteratedDeriv 2 v x ^ 3)
    have hb := ((hasDerivAt_pow' (hasDerivAt_id (deriv v x)) (m - 1)).const_mul β).div_const
      (iteratedDeriv 2 v x)
    exact (hasDerivAt_of_eq ((ha.add hb).add_const (δ * x))
      (fun _ ↦ by simp only [genThirdOrder_apply]; rfl)
      (by simp only [id_eq, hm_sub]; ring)).deriv
  have hpη2 : deriv (fun w ↦ genThirdOrder α β δ m x (v x) (deriv v x) w
      (iteratedDeriv 3 v x)) (iteratedDeriv 2 v x) =
      -3 * α * deriv v x ^ m * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 4 -
        β * deriv v x ^ (m - 1) / iteratedDeriv 2 v x ^ 2 := by
    have ha := hasDerivAt_div' (hasDerivAt_const (iteratedDeriv 2 v x)
        (α * deriv v x ^ m * iteratedDeriv 3 v x))
      (hasDerivAt_cube' (hasDerivAt_id (iteratedDeriv 2 v x))) (pow_ne_zero 3 hv2)
    have hb := hasDerivAt_div' (hasDerivAt_const (iteratedDeriv 2 v x) (β * deriv v x ^ (m - 1)))
      (hasDerivAt_id (iteratedDeriv 2 v x)) hv2
    exact (hasDerivAt_of_eq ((ha.add hb).add_const (δ * x))
      (fun _ ↦ by simp only [genThirdOrder_apply]; rfl)
      (by simp only [id_eq]; field_simp [hv2]; ring)).deriv
  have hpη3 : deriv (fun w ↦ genThirdOrder α β δ m x (v x) (deriv v x) (iteratedDeriv 2 v x) w)
      (iteratedDeriv 3 v x) = α * deriv v x ^ m / iteratedDeriv 2 v x ^ 3 :=
    (hasDerivAt_of_eq ((((hasDerivAt_id (iteratedDeriv 3 v x)).const_mul
      (α * deriv v x ^ m)).div_const (iteratedDeriv 2 v x ^ 3)).add_const
      (β * deriv v x ^ (m - 1) / iteratedDeriv 2 v x + δ * x))
      (fun _ ↦ by simp only [genThirdOrder_apply, id_eq]; ring) (by ring)).deriv
  let n1f : ℝ → ℝ := fun s ↦
    α * ((m : ℝ) * deriv v s ^ (m - 1) * iteratedDeriv 2 v s * iteratedDeriv 3 v s +
      deriv v s ^ m * iteratedDeriv 4 v s)
  let n2f : ℝ → ℝ := fun s ↦ 3 * α * deriv v s ^ m * iteratedDeriv 3 v s ^ 2
  let n4f : ℝ → ℝ := fun s ↦ β * deriv v s ^ (m - 1) * iteratedDeriv 3 v s
  let d1ηf : ℝ → ℝ := fun s ↦
    n1f s / iteratedDeriv 2 v s ^ 3 - n2f s / iteratedDeriv 2 v s ^ 4 +
      β * ((m - 1 : ℕ) : ℝ) * deriv v s ^ (m - 2) - n4f s / iteratedDeriv 2 v s ^ 2 + δ
  have hd1η_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (evalThirdOrder (genThirdOrder α β δ m) v) (d1ηf s) s := by
    filter_upwards [hv₂_ev] with s h2s
    have ha := hasDerivAt_div'
      (hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ s) m).const_mul α) (hv₃d s))
      (hasDerivAt_cube' (hv₂d s)) (pow_ne_zero 3 h2s)
    have hb := hasDerivAt_div' ((hasDerivAt_pow' (hv₁ s) (m - 1)).const_mul β) (hv₂d s) h2s
    exact hasDerivAt_of_eq ((ha.add hb).add ((hasDerivAt_id s).const_mul δ))
      (fun _ ↦ by simp only [evalThirdOrder_apply, genThirdOrder_apply]; rfl)
      (by dsimp [d1ηf, n1f, n2f, n4f]; rw [hm_sub]; field_simp [h2s]; ring)
  have hn1 : HasDerivAt n1f
      (α * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * deriv v x ^ (m - 2) * iteratedDeriv 2 v x ^ 2 *
        iteratedDeriv 3 v x + (m : ℝ) * deriv v x ^ (m - 1) * iteratedDeriv 3 v x ^ 2 +
        2 * (m : ℝ) * deriv v x ^ (m - 1) * iteratedDeriv 2 v x * iteratedDeriv 4 v x +
        deriv v x ^ m * iteratedDeriv 5 v x)) x := by
    have hA := hasDerivAt_mul'
      (hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ x) (m - 1)).const_mul (m : ℝ)) (hv₂d x)) (hv₃d x)
    have hB := hasDerivAt_mul' (hasDerivAt_pow' (hv₁ x) m) (hv₄d x)
    exact hasDerivAt_of_eq ((hA.add hB).const_mul α) (fun _ ↦ rfl) (by rw [hm_sub]; ring)
  have hn2 : HasDerivAt n2f
      (3 * α * ((m : ℝ) * deriv v x ^ (m - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x ^ 2 +
        2 * deriv v x ^ m * iteratedDeriv 3 v x * iteratedDeriv 4 v x)) x :=
    hasDerivAt_of_eq (hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ x) m).const_mul (3 * α))
      (hasDerivAt_sq' (hv₃d x))) (fun _ ↦ rfl) (by ring)
  have hn4 : HasDerivAt n4f
      (β * (((m - 1 : ℕ) : ℝ) * deriv v x ^ (m - 2) * iteratedDeriv 2 v x * iteratedDeriv 3 v x +
        deriv v x ^ (m - 1) * iteratedDeriv 4 v x)) x :=
    hasDerivAt_of_eq (hasDerivAt_mul' ((hasDerivAt_pow' (hv₁ x) (m - 1)).const_mul β) (hv₃d x))
      (fun _ ↦ rfl) (by rw [hm_sub]; ring)
  have ht1 := hasDerivAt_div' hn1 (hasDerivAt_cube' (hv₂d x)) (pow_ne_zero 3 hv2)
  have ht2 := hasDerivAt_div' hn2 (hasDerivAt_pow' (hv₂d x) 4) (pow_ne_zero 4 hv2)
  have ht3 := (hasDerivAt_pow' (hv₁ x) (m - 2)).const_mul (β * ((m - 1 : ℕ) : ℝ))
  have ht4 := hasDerivAt_div' hn4 (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv2)
  have hd2η_val := (((ht1.sub ht2).add ht3).sub ht4).add_const δ
  have hd2η_eq := iteratedDeriv_two_eq_of_eventually hd1η_ev hd2η_val
  have hd2η_clean : iteratedDeriv 2 (evalThirdOrder (genThirdOrder α β δ m) v) x =
      let v₁ := deriv v x; let v₂ := iteratedDeriv 2 v x; let v₃ := iteratedDeriv 3 v x
      let v₄ := iteratedDeriv 4 v x; let v₅ := iteratedDeriv 5 v x
      let n1 := α * ((m : ℝ) * v₁ ^ (m - 1) * v₂ * v₃ + v₁ ^ m * v₄)
      let dn1 := α * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * v₁ ^ (m - 2) * v₂ ^ 2 * v₃ +
        (m : ℝ) * v₁ ^ (m - 1) * v₃ ^ 2 +
        2 * (m : ℝ) * v₁ ^ (m - 1) * v₂ * v₄ + v₁ ^ m * v₅)
      let n2 := 3 * α * v₁ ^ m * v₃ ^ 2
      let dn2 := 3 * α * ((m : ℝ) * v₁ ^ (m - 1) * v₂ * v₃ ^ 2 + 2 * v₁ ^ m * v₃ * v₄)
      let n4 := β * v₁ ^ (m - 1) * v₃
      let dn4 := β * (((m - 1 : ℕ) : ℝ) * v₁ ^ (m - 2) * v₂ * v₃ + v₁ ^ (m - 1) * v₄)
      (dn1 * v₂ ^ 3 - n1 * (3 * v₂ ^ 2 * v₃)) / (v₂ ^ 3) ^ 2 -
        (dn2 * v₂ ^ 4 - n2 * (4 * v₂ ^ 3 * v₃)) / (v₂ ^ 4) ^ 2 +
        β * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * v₁ ^ (m - 3) * v₂ -
        (dn4 * v₂ ^ 2 - n4 * (2 * v₂ * v₃)) / (v₂ ^ 2) ^ 2 := by
    rw [hd2η_eq]
    dsimp [n1f, n2f, n4f]
    rw [show m - 2 - 1 = m - 3 by omega]
    ring
  rw [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply, evalThirdOrder_apply,
    hp0, hp1, hp2, hd1F, hd2F, hpη0, hpη1, hpη2, hpη3,
    (hd1η_ev.self_of_nhds).deriv, hd2η_clean]
  dsimp [d1ηf, n1f, n2f, n4f]
  simp only [zero_mul, zero_add]

/-- Commutator expansion of `powerDiffOp a q b r` against `negPowVxxRHS p` when `v₂ x ≠ 0`. -/
theorem negPowVxx_powerDiffOp_comm (p q r : ℕ) (a b : ℝ) {v ψ : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) (hψ : ContDiff ℝ 3 ψ) {x : ℝ} (hv2 : iteratedDeriv 2 v x ≠ 0) :
    let v₁ := deriv v x; let v₂ := iteratedDeriv 2 v x
    let v₃ := iteratedDeriv 3 v x; let v₄ := iteratedDeriv 4 v x
    let ψ₀ := ψ x; let ψ₁ := deriv ψ x
    let ψ₂ := iteratedDeriv 2 ψ x; let ψ₃ := iteratedDeriv 3 ψ x
    let d1F := -(p : ℝ) * v₁ ^ (p - 1) + v₁ ^ p * v₃ / v₂ ^ 2
    let d2F := -(p : ℝ) * ((p : ℝ) - 1) * v₁ ^ (p - 2) * v₂ +
      ((p : ℝ) * v₁ ^ (p - 1) * v₂ * v₃ + v₁ ^ p * v₄) / v₂ ^ 2 -
      2 * v₁ ^ p * v₃ ^ 2 / v₂ ^ 3
    let d1G1 := a * ((q : ℝ) * v₁ ^ (q - 1) * v₂ ^ 2 - v₁ ^ q * v₃) / v₂ ^ 2
    let d2G1 := a * (((q : ℝ) * ((q : ℝ) - 1) * v₁ ^ (q - 2) * v₂ ^ 3 +
      2 * (q : ℝ) * v₁ ^ (q - 1) * v₂ * v₃ -
      ((q : ℝ) * v₁ ^ (q - 1) * v₂ * v₃ + v₁ ^ q * v₄)) * v₂ ^ 2 -
      ((q : ℝ) * v₁ ^ (q - 1) * v₂ ^ 2 - v₁ ^ q * v₃) * (2 * v₂ * v₃)) / (v₂ ^ 2) ^ 2
    let d1G0 := b * (r : ℝ) * v₁ ^ (r - 1) * v₂
    let d2G0 := b * (r : ℝ) * (((r : ℝ) - 1) * v₁ ^ (r - 2) * v₂ ^ 2 + v₁ ^ (r - 1) * v₃)
    let d1F1 := -(p : ℝ) * ((p : ℝ) - 1) * v₁ ^ (p - 2) + (p : ℝ) * v₁ ^ (p - 1) * v₃ / v₂ ^ 2
    let d1F2 := (p : ℝ) * v₁ ^ (p - 1) / v₂ - 2 * v₁ ^ p * v₃ / v₂ ^ 3
    frechetDeriv2 (negPowVxxRHS p) v ((powerDiffOp a q b r).apply v ψ) x -
      (powerDiffOp a q b r).apply v (frechetDeriv2 (negPowVxxRHS p) v ψ) x -
      (powerDiffOp a q b r).dtApply (negPowVxxRHS p) v ψ x =
    (-(p : ℝ) * v₁ ^ (p - 1) / v₂) * (d1G1 * ψ₁ + (a * v₁ ^ q / v₂) * ψ₂ + d1G0 * ψ₀ +
        b * v₁ ^ r * ψ₁) +
      (v₁ ^ p / v₂ ^ 2) * (d2G1 * ψ₁ + 2 * d1G1 * ψ₂ + (a * v₁ ^ q / v₂) * ψ₃ +
        d2G0 * ψ₀ + 2 * d1G0 * ψ₁ + b * v₁ ^ r * ψ₂) -
      ((a * v₁ ^ q / v₂) * (d1F1 * ψ₁ + (-(p : ℝ) * v₁ ^ (p - 1) / v₂) * ψ₂ +
          d1F2 * ψ₂ + (v₁ ^ p / v₂ ^ 2) * ψ₃) +
        b * v₁ ^ r * ((-(p : ℝ) * v₁ ^ (p - 1) / v₂) * ψ₁ + (v₁ ^ p / v₂ ^ 2) * ψ₂)) -
      ((a * ((q : ℝ) * v₁ ^ (q - 1) * v₂ * d1F - v₁ ^ q * d2F) / v₂ ^ 2) * ψ₁ +
        b * (r : ℝ) * v₁ ^ (r - 1) * d1F * ψ₀) := by
  obtain ⟨hp0, hp1, hp2, hd1F, hd2F⟩ := negPowVxx_derivs2 p hv hv2
  obtain ⟨_, hv₁, hv₂d, hv₃d, hv₂_ev, _⟩ := negPowVxx_jet_nhds p hv hv2
  have hψ1 : ∀ s, HasDerivAt ψ (deriv ψ s) s := hasDerivAt_0 hψ (by norm_num)
  have hψ2 : ∀ s, HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ s) s := hasDerivAt_1 hψ (by norm_num)
  have hψ3 := hasDerivAt_iteratedDeriv 2 hψ (by norm_num) x
  let g1f : ℝ → ℝ := fun s ↦ a * deriv v s ^ q / iteratedDeriv 2 v s
  let d1g1f : ℝ → ℝ := fun s ↦
    a * ((q : ℝ) * deriv v s ^ (q - 1) * iteratedDeriv 2 v s ^ 2 -
      deriv v s ^ q * iteratedDeriv 3 v s) / iteratedDeriv 2 v s ^ 2
  have hg1_ev : ∀ᶠ s in 𝓝 x, HasDerivAt g1f (d1g1f s) s := by
    filter_upwards [hv₂_ev] with s h2s
    exact hasDerivAt_of_eq
      (hasDerivAt_div' ((hasDerivAt_pow' (hv₁ s) q).const_mul a) (hv₂d s) h2s)
      (fun _ ↦ rfl) (by dsimp [d1g1f]; field_simp [h2s])
  have hq_pow : HasDerivAt (fun s ↦ (q : ℝ) * deriv v s ^ (q - 1))
      ((q : ℝ) * ((q : ℝ) - 1) * deriv v x ^ (q - 2) * iteratedDeriv 2 v x) x :=
    hasDerivAt_of_eq (hasDerivAt_mul_pow_pred 1 q (hv₁ x)) (fun _ ↦ by simp) (by simp)
  have hd2g1 := hasDerivAt_div'
    ((hasDerivAt_sub'
      (hasDerivAt_mul' hq_pow (hasDerivAt_sq' (hv₂d x)))
      (hasDerivAt_mul' (hasDerivAt_pow' (hv₁ x) q) (hv₃d x))).const_mul a)
    (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv2)
  let g0f : ℝ → ℝ := fun s ↦ b * deriv v s ^ r
  let d1g0f : ℝ → ℝ := fun s ↦ b * (r : ℝ) * deriv v s ^ (r - 1) * iteratedDeriv 2 v s
  have hg0 : ∀ s, HasDerivAt g0f (d1g0f s) s := fun s ↦
    hasDerivAt_of_eq ((hasDerivAt_pow' (hv₁ s) r).const_mul b) (fun _ ↦ rfl)
      (by dsimp [d1g0f]; ring)
  have hd2g0 := hasDerivAt_mul' (hasDerivAt_mul_pow_pred b r (hv₁ x)) (hv₂d x)
  let d1R : ℝ → ℝ := fun s ↦ d1g1f s * deriv ψ s + g1f s * iteratedDeriv 2 ψ s +
    d1g0f s * ψ s + g0f s * deriv ψ s
  have hd1R_ev : ∀ᶠ s in 𝓝 x, HasDerivAt ((powerDiffOp a q b r).apply v ψ) (d1R s) s := by
    filter_upwards [hg1_ev] with s h1
    exact hasDerivAt_of_eq (hasDerivAt_add' (hasDerivAt_mul' h1 (hψ2 s))
      (hasDerivAt_mul' (hg0 s) (hψ1 s)))
      (fun _ ↦ by
        simp only [FirstOrderDiffOp.apply_eval, evalSecondOrder_apply, powerDiffOp_g1,
          powerDiffOp_g0, g1f, g0f])
      (by dsimp [d1R]; ring)
  have hd2R := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_mul' hd2g1 (hψ2 x))
      (hasDerivAt_mul' (hg1_ev.self_of_nhds) hψ3))
    (hasDerivAt_add' (hasDerivAt_mul' hd2g0 (hψ1 x)) (hasDerivAt_mul' (hg0 x) (hψ2 x)))
  let f1f : ℝ → ℝ := fun s ↦ -(p : ℝ) * deriv v s ^ (p - 1) / iteratedDeriv 2 v s
  let f2f : ℝ → ℝ := fun s ↦ deriv v s ^ p / iteratedDeriv 2 v s ^ 2
  have hp_pow : HasDerivAt (fun s ↦ -(p : ℝ) * deriv v s ^ (p - 1))
      (-(p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 2 v x) x :=
    hasDerivAt_of_eq (hasDerivAt_mul_pow_pred (-1) p (hv₁ x)) (fun _ ↦ by ring) (by ring)
  have hf1 : HasDerivAt f1f
      (-(p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) +
        (p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2) x :=
    hasDerivAt_of_eq (hasDerivAt_div' hp_pow (hv₂d x) hv2) (fun _ ↦ rfl)
      (by field_simp [hv2]; ring)
  have hf2 : HasDerivAt f2f
      ((p : ℝ) * deriv v x ^ (p - 1) / iteratedDeriv 2 v x -
        2 * deriv v x ^ p * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 3) x :=
    hasDerivAt_of_eq (hasDerivAt_div' (hasDerivAt_pow' (hv₁ x) p) (hasDerivAt_sq' (hv₂d x))
      (pow_ne_zero 2 hv2)) (fun _ ↦ rfl) (by field_simp [hv2])
  have hdFstar_ev : frechetDeriv2 (negPowVxxRHS p) v ψ =ᶠ[𝓝 x]
      fun s ↦ f1f s * deriv ψ s + f2f s * iteratedDeriv 2 ψ s := by
    filter_upwards [hv₂_ev] with s h2s
    obtain ⟨h0, h1, h2, _, _⟩ := negPowVxx_derivs2 p hv h2s
    simp only [frechetDeriv2_apply, h0, h1, h2, f1f, f2f, zero_mul, zero_add]
  have hdFstar := hasDerivAt_add' (hasDerivAt_mul' hf1 (hψ2 x)) (hasDerivAt_mul' hf2 hψ3)
  have hpG1_1 : partialUx (powerDiffOp a q b r).g1 (v x) (deriv v x) (iteratedDeriv 2 v x) =
      a * (q : ℝ) * deriv v x ^ (q - 1) / iteratedDeriv 2 v x := by
    rw [partialUx_apply]
    exact (hasDerivAt_of_eq (((hasDerivAt_pow' (hasDerivAt_id (deriv v x)) q).const_mul a).div_const
      (iteratedDeriv 2 v x))
      (fun _ ↦ by simp only [powerDiffOp_g1]; rfl) (by simp only [id_eq]; ring)).deriv
  have hpG1_2 : partialUxx (powerDiffOp a q b r).g1 (v x) (deriv v x) (iteratedDeriv 2 v x) =
      -a * deriv v x ^ q / iteratedDeriv 2 v x ^ 2 := by
    rw [partialUxx_apply]
    exact (hasDerivAt_of_eq
      (hasDerivAt_div' (hasDerivAt_const (iteratedDeriv 2 v x) (a * deriv v x ^ q))
        (hasDerivAt_id (iteratedDeriv 2 v x)) hv2)
      (fun _ ↦ by simp only [powerDiffOp_g1]; rfl)
      (by simp only [id_eq]; field_simp [hv2]; ring)).deriv
  have hpG0_1 : partialUx (powerDiffOp a q b r).g0 (v x) (deriv v x) (iteratedDeriv 2 v x) =
      b * (r : ℝ) * deriv v x ^ (r - 1) := by
    rw [partialUx_apply]
    exact (hasDerivAt_of_eq ((hasDerivAt_pow' (hasDerivAt_id (deriv v x)) r).const_mul b)
      (fun _ ↦ by simp only [powerDiffOp_g0]; rfl) (by simp only [id_eq]; ring)).deriv
  have hd2R' : HasDerivAt d1R _ x :=
    hasDerivAt_of_eq hd2R (fun _ ↦ by dsimp [d1R, d1g1f, d1g0f]; ring) rfl
  have hd2R_eq : iteratedDeriv 2 ((powerDiffOp a q b r).apply v ψ) x =
      let v₁ := deriv v x; let v₂ := iteratedDeriv 2 v x
      let v₃ := iteratedDeriv 3 v x; let v₄ := iteratedDeriv 4 v x
      let ψ₀ := ψ x; let ψ₁ := deriv ψ x
      let ψ₂ := iteratedDeriv 2 ψ x; let ψ₃ := iteratedDeriv 3 ψ x
      let d1G1 := a * ((q : ℝ) * v₁ ^ (q - 1) * v₂ ^ 2 - v₁ ^ q * v₃) / v₂ ^ 2
      let d2G1 := a * (((q : ℝ) * ((q : ℝ) - 1) * v₁ ^ (q - 2) * v₂ ^ 3 +
        2 * (q : ℝ) * v₁ ^ (q - 1) * v₂ * v₃ -
        ((q : ℝ) * v₁ ^ (q - 1) * v₂ * v₃ + v₁ ^ q * v₄)) * v₂ ^ 2 -
        ((q : ℝ) * v₁ ^ (q - 1) * v₂ ^ 2 - v₁ ^ q * v₃) * (2 * v₂ * v₃)) / (v₂ ^ 2) ^ 2
      let d1G0 := b * (r : ℝ) * v₁ ^ (r - 1) * v₂
      let d2G0 := b * (r : ℝ) * (((r : ℝ) - 1) * v₁ ^ (r - 2) * v₂ ^ 2 + v₁ ^ (r - 1) * v₃)
      d2G1 * ψ₁ + 2 * d1G1 * ψ₂ + (a * v₁ ^ q / v₂) * ψ₃ +
        d2G0 * ψ₀ + 2 * d1G0 * ψ₁ + b * v₁ ^ r * ψ₂ := by
    rw [iteratedDeriv_two_eq_of_eventually hd1R_ev hd2R']
    dsimp [d1g1f, g1f, d1g0f, g0f]
    ring
  have hdtG1_eq : (a * (q : ℝ) * deriv v x ^ (q - 1) / iteratedDeriv 2 v x) *
        (-(p : ℝ) * deriv v x ^ (p - 1) +
          deriv v x ^ p * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2) +
      (-a * deriv v x ^ q / iteratedDeriv 2 v x ^ 2) *
        (-(p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 2 v x +
          ((p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x +
            deriv v x ^ p * iteratedDeriv 4 v x) / iteratedDeriv 2 v x ^ 2 -
          2 * deriv v x ^ p * iteratedDeriv 3 v x ^ 2 / iteratedDeriv 2 v x ^ 3) =
      a * ((q : ℝ) * deriv v x ^ (q - 1) * iteratedDeriv 2 v x *
          (-(p : ℝ) * deriv v x ^ (p - 1) +
            deriv v x ^ p * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2) -
        deriv v x ^ q *
          (-(p : ℝ) * ((p : ℝ) - 1) * deriv v x ^ (p - 2) * iteratedDeriv 2 v x +
            ((p : ℝ) * deriv v x ^ (p - 1) * iteratedDeriv 2 v x * iteratedDeriv 3 v x +
              deriv v x ^ p * iteratedDeriv 4 v x) / iteratedDeriv 2 v x ^ 2 -
            2 * deriv v x ^ p * iteratedDeriv 3 v x ^ 2 / iteratedDeriv 2 v x ^ 3)) /
        iteratedDeriv 2 v x ^ 2 := by
    field_simp [hv2]
    ring
  simp only [frechetDeriv2_apply, FirstOrderDiffOp.apply_eval, FirstOrderDiffOp.dtApply_eval,
    dtAlongFlow2_apply, evalSecondOrder_apply, hp0, hp1, hp2, hd1F, hd2F, hpG1_1, hpG1_2, hpG0_1,
    (hd1R_ev.self_of_nhds).deriv, hd2R_eq, hdFstar_ev.deriv_eq, hdFstar.deriv, zero_mul, zero_add]
  simp only [powerDiffOp_g1, powerDiffOp_g0, partialU_apply, partialUxx_apply, deriv_const,
    zero_mul, zero_add]
  dsimp [d1R, d1g1f, g1f, d1g0f, g0f, f1f, f2f]
  rw [hdtG1_eq]
  simp only [add_assoc, add_zero]

/-- Lie-Bäcklund symmetry verification for `negPowVxxRHS 0` ($v_t = -1/v_{xx}$) and
`genThirdOrder 1 β δ 0` ($v_t = v_{xxx}/v_{xx}^3 + \beta/v_{xx} + \delta x$). -/
theorem negPowVxx0_genThirdOrder_symm (β δ : ℝ) :
    IsLieBacklundSymmetryOn (negPowVxxRHS 0) (genThirdOrder 1 β δ 0) {p | p.2.2.2 ≠ 0} := by
  rw [isLieBacklundSymmetryOn_iff]
  intro v hv x hv2
  simp only [Set.mem_ofPred_eq] at hv2
  rw [negPowVxx_genThirdOrder_res 0 0 1 β δ hv hv2, negPowVxx_deriv3 0 hv hv2]
  simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, zero_div, zero_mul, zero_add,
    pow_zero, one_mul, sub_zero, add_zero]
  field_simp [hv2]
  ring

/-- Differential recursion operator verification for `negPowVxxRHS 0` ($v_t = -1/v_{xx}$) and
`powerDiffOp 1 0 b 0` ($R[v] = \frac{1}{v_{xx}} D_x + b$). -/
theorem negPowVxx0_constOp_recOp (b : ℝ) :
    IsDiffRecursionOpOn (negPowVxxRHS 0) (powerDiffOp 1 0 b 0) {p | p.2.2 ≠ 0} := by
  rw [isDiffRecursionOpOn_iff]
  intro v hv ψ hψ x hv2
  simp only [Set.mem_ofPred_eq] at hv2
  rw [← sub_eq_zero, negPowVxx_powerDiffOp_comm 0 0 0 1 b hv hψ hv2]
  simp only [Nat.zero_sub, Nat.cast_zero, neg_zero, zero_mul, zero_add, add_zero,
    zero_div, pow_zero, one_mul]
  field_simp [hv2]
  ring

end Papers.arxiv_2406_07425
