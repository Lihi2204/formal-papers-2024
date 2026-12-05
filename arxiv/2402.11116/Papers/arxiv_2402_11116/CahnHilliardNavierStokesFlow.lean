module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11116.CahnHilliardEulerCases
public import Papers.arxiv_2402_11116.CahnHilliardNavierStokesLaws

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Total Cahn–Hilliard–Navier–Stokes Metriplectic Flow and Strong `a ∈ {0, 1}` PDE Systems

Section 3.3 (`\label{ssec:chns4MB}`, lines 1504–1572) of `arXiv:2402.11116v1` under standard Lean
axioms:

1. **Total CHNS vector field and `C³` chemical potential regularity**: `chnsTotalField`,
   `chnsVelocityField`, `contDiffOn_chnsChemPot_three`, and `continuousPhaseFieldOn_chnsTotalField`.
2. **Weak, 2-bracket, and smooth-boundary CHNS evolution**: `chns_evolution_weak_eq`,
   `chns_twoBracket_evolution_weak_eq`, `chns_evolution_weak_iff`, and
   `chns_evolution_eq_of_isCompactSmoothDomain`.
3. **Strong CHNS PDEs for `a = 1` (`\eqref{Dpvt31}`–`\eqref{Dpst31}`) and `a = 0`
   (`\eqref{Dpvt30}`–`\eqref{Dpst30}`)**: `chns_momentum_one_eq`, `chns_velocity_one_eq`,
   `chns_momentum_zero_eq`, `chns_velocity_zero_eq`, `chns_density_eq`, `chns_conc_eq`,
   `chns_totalEntropy_eq`, `chns_totalEntropy_one_eq`, `chns_totalEntropy_zero_eq`, and
   `chns_totalEntropy_observable_eq`.
4. **Joint witness specialization** (`chnsWitness_totalField_eq`): verifies regularity, weak
   evolution, boundary conditions, and strong `a = 1` and `a = 0` CHNS PDEs on `chnsWitnessState`.

## Main declarations

- `Papers.arxiv_2402_11116.chnsTotalField`, `Papers.arxiv_2402_11116.chnsVelocityField`,
  `Papers.arxiv_2402_11116.contDiffOn_chnsChemPot_three`,
  `Papers.arxiv_2402_11116.continuousPhaseFieldOn_chnsTotalField`
- `Papers.arxiv_2402_11116.chns_evolution_weak_eq`,
  `Papers.arxiv_2402_11116.chns_twoBracket_evolution_weak_eq`,
  `Papers.arxiv_2402_11116.chns_evolution_weak_iff`,
  `Papers.arxiv_2402_11116.chns_evolution_eq_of_isCompactSmoothDomain`
- `Papers.arxiv_2402_11116.chns_momentum_one_eq`,
  `Papers.arxiv_2402_11116.chns_velocity_one_eq`,
  `Papers.arxiv_2402_11116.chns_momentum_zero_eq`,
  `Papers.arxiv_2402_11116.chns_velocity_zero_eq`, `Papers.arxiv_2402_11116.chns_density_eq`,
  `Papers.arxiv_2402_11116.chns_conc_eq`, `Papers.arxiv_2402_11116.chns_totalEntropy_eq`,
  `Papers.arxiv_2402_11116.chns_totalEntropy_one_eq`,
  `Papers.arxiv_2402_11116.chns_totalEntropy_zero_eq`,
  `Papers.arxiv_2402_11116.chns_totalEntropy_observable_eq`,
  `Papers.arxiv_2402_11116.chnsWitness_totalField_eq`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`), `\label{ssec:chns4MB}`:
  - Total metriplectic flow (lines 1504–1510).
  - `a = 1` CHNS PDEs `\eqref{Dpvt31}`–`\eqref{Dpst31}` (lines 1511–1539).
  - `a = 0` CHNS PDEs `\eqref{Dpvt30}`–`\eqref{Dpst30}` (lines 1540–1572).
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

private lemma diffAt_div_flow {f g : Space3 → ℝ} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x :=
  (hf.mul ((hasDerivAt_inv hg0).differentiableAt.comp x hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)

private lemma contDiffOn_thermo_four {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    ContDiffOn ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ tempFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} ∧
      ContDiffOn ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ chemPotFromU u q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hfd : ContDiffOn ℝ 4 (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)) S :=
    hu.fderiv_of_isOpen isOpen_posFst (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) q :=
    fun q hq ↦ (hu.contDiffAt (isOpen_posFst.mem_nhds hq)).differentiableAt (by norm_num)
  refine ⟨?_, ?_⟩
  · refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).congr
      fun q hq ↦ ?_
    simpa using (fderiv_internalEnergy_apply (Set.mem_ofPred_eq.mp hq).ne'
      (hdiff q hq) (0, 1, 0)).symm
  · refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).congr
      fun q hq ↦ ?_
    simpa using (fderiv_internalEnergy_apply (Set.mem_ofPred_eq.mp hq).ne'
      (hdiff q hq) (0, 0, 1)).symm

/-! ### 1. Total CHNS Vector Field, Velocity Field, and `C³` Chemical Potential Regularity -/

/-- Total CHNS metriplectic evolution vector field
`∂_t ψ̂ = J^a(ψ̂)(δH^a/δψ̂) + chnsDissipativeField(ψ̂)` (`main.tex:1506`). -/
def chnsTotalField (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace) : PhaseSpace :=
  let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
  let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
  let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
  cheHamiltonianField a lam_u lam_s Γ u ψHat +
    chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ

theorem chnsTotalField_def (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace) :
    chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat =
      cheHamiltonianField a lam_u lam_s Γ u ψHat +
        chnsDissipativeField η ζ κ D a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s)
            (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat) := by rfl

@[simp, grind =]
theorem chnsTotalField_fst (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) :
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).1 x =
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x +
        (chnsDissipativeField η ζ κ D a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s)
            (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat)).1 x := by rfl

@[simp, grind =]
theorem chnsTotalField_snd_fst (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) :
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 x =
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x := by
  rw [chnsTotalField_def]; simp

@[simp, grind =]
theorem chnsTotalField_snd_snd_fst (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) :
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.1 x =
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.1 x +
        (chnsDissipativeField η ζ κ D a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s)
            (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat)).2.2.1 x := by rfl

@[simp, grind =]
theorem chnsTotalField_snd_snd_snd (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) :
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.2 x =
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.2 x +
        (chnsDissipativeField η ζ κ D a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
          (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s)
            (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 u ψHat)).2.2.2 x := by rfl

/-- Velocity time-derivative field `∂_t v = ρ⁻¹ (∂_t m - (∂_t ρ) v)` for the full CHNS flow
(`\eqref{Dpvt31}`, `\eqref{Dpvt30}`). -/
def chnsVelocityField (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) : Space3 :=
  (1 / ψHat.2.1 x) • ((chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).1 x -
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 x • ((1 / ψHat.2.1 x) • ψHat.1 x))

theorem chnsVelocityField_def (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) :
    chnsVelocityField a lam_u lam_s Γ u η ζ κ D ψHat x =
      (1 / ψHat.2.1 x) • ((chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).1 x -
        (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 x •
          ((1 / ψHat.2.1 x) • ψHat.1 x)) := by rfl

@[simp, grind =]
theorem chnsVelocityField_apply (a lam_u lam_s : ℝ) (Γ : Space3 → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3) (ψHat : PhaseSpace)
    (x : Space3) :
    chnsVelocityField a lam_u lam_s Γ u η ζ κ D ψHat x =
      (1 / ψHat.2.1 x) • ((chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).1 x -
        (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 x •
          ((1 / ψHat.2.1 x) • ψHat.1 x)) := by rfl

/-- `C⁴` temperature and `C³` generalized chemical potential `μ^a_Γ` on open `Ω` from `C⁵` state,
internal energy, and `Γ²`. -/
theorem contDiffOn_chnsChemPot_three {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 Ω ψHat)
    (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2)) :
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    ContDiffOn ℝ 4 T Ω ∧
      ContDiffOn ℝ 3 (chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat) Ω := by
  intro T
  rcases (smoothPhaseFieldOn_iff 5 Ω ψHat).mp hψ with ⟨_, hρ_cd, hc_cd, hσ_cd⟩
  rcases contDiffOn_thermo_four hu with ⟨hT_u, hμ_u⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  let qMap : Space3 → ℝ × ℝ × ℝ := fun x ↦
    (ψHat.2.1 x, ψHat.2.2.2 x / ψHat.2.1 x, ψHat.2.2.1 x / ψHat.2.1 x)
  have hq4 : ContDiffOn ℝ 4 qMap Ω :=
    (hρ_cd.of_le (by norm_num)).prodMk
      (((hσ_cd.of_le (by norm_num)).div (hρ_cd.of_le (by norm_num)) hρne).prodMk
        ((hc_cd.of_le (by norm_num)).div (hρ_cd.of_le (by norm_num)) hρne))
  have hqS : Set.MapsTo qMap Ω {q : ℝ × ℝ × ℝ | 0 < q.1} := fun x hx ↦ hρ x hx
  have hT4 : ContDiffOn ℝ 4 T Ω := (hT_u.comp hq4 hqS).congr fun x _ ↦ by
    dsimp only [T]; rw [chnsHamiltonianDeriv_snd_snd_snd]; rfl
  have hlam4 : ContDiffOn ℝ 4 (fun y ↦ chnsLamF lam_u lam_s (T y)) Ω :=
    ((contDiffOn_const (c := lam_u)).sub (hT4.mul (contDiffOn_const (c := lam_s)))).congr
      fun _ _ ↦ by simp [chnsLamF_apply]
  have hcap4 := chnsCapFlux_contDiffOn (k := 4) (a := a) (lam_s := 1) (by norm_num) hΩ hρ_cd
    hc_cd hρ hΓ hΓ5 hlam4
  have hdiv3 := contDiffOn_divVec (k := 3) hΩ hcap4
  have hμ_bulk3 : ContDiffOn ℝ 3 (fun x ↦
      chemPotFromU u (ψHat.2.1 x) (ψHat.2.2.2 x / ψHat.2.1 x) (ψHat.2.2.1 x / ψHat.2.1 x)) Ω :=
    (hμ_u.of_le (by norm_num)).comp (hq4.of_le (by norm_num)) hqS
  refine ⟨hT4, (hμ_bulk3.sub (((contDiffOn_const (c := (1 : ℝ))).div
    (hρ_cd.of_le (by norm_num)) hρne).mul hdiv3)).congr fun x _ ↦ ?_⟩
  rw [chnsChemPot_apply]
  congr 2; exact congr_arg (fun F ↦ TauCeti.PDE.divVec F x) (funext fun y ↦ by
    simp only [chnsCapFlux_apply, mul_one]; exact congr_arg (· • _) (by ring))

/-- Continuity of `chnsTotalField` on open `Ω`. -/
theorem continuousPhaseFieldOn_chnsTotalField {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ}
    {κ D : Space3 → Space3 →L[ℝ] Space3} {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hT0 : ∀ x ∈ Ω, (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 2 D Ω) :
    ContinuousPhaseFieldOn Ω (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat) := by
  have hψ3 := smoothPhaseFieldOn_of_le (by norm_num : (3 : ℕ∞ω) ≤ 5) hψ
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ
  have hu3 := hu.of_le (by norm_num : (3 : ℕ∞ω) ≤ 5)
  have hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2) := hΓ5.of_le (by norm_num)
  rcases contDiffOn_chnsChemPot_three (a := a) (lam_u := lam_u) (lam_s := lam_s) hΩ hψ hρ hu
    hΓ hΓ5 with ⟨hT4, hμ3⟩
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu3 with ⟨hv2, _, _, _⟩
  have hv2' : ContDiffOn ℝ 2 (chnsHamiltonianDeriv a lam_u Γ u ψHat).1 Ω :=
    hv2.congr fun x _ ↦ by rw [chnsHamiltonianDeriv_fst, geHamiltonianDeriv_fst]
  have hId := continuousPhaseFieldOn_cheHamiltonianField (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ3 hρ hu3 hΓ hΓ3
  have hDiss := continuousPhaseFieldOn_chnsDissipativeField (a := a) (lam_s := lam_s) hΩ hψ2 hρ
    hΓ hη hζ hκ hD (hT4.of_le (by norm_num)) hv2' hμ3 hT0
  exact continuousPhaseFieldOn_add hId hDiss

/-! ### 2. Weak, 2-Bracket, and Compact Smooth-Domain CHNS Evolution (`main.tex:1506`) -/

/-- Weak CHNS metriplectic evolution identity (`main.tex:1506`):
`{o, H^a}^a + (o, H^a; S^a, H^a)^a = ⟨chnsTotalField, ξo⟩`. -/
theorem chns_evolution_weak_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hT0 : ∀ x ∈ Ω, (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 2 D Ω)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψHat ξo)
    (hto : IsTestVariation Ω ξo) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    chnsPoissonBracket a lam_s Γ Ω o H ψHat +
        chnsFourBracket Ω η ζ κ D T a lam_s Γ o H S H ψHat =
      l2Pairing Ω (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat) ξo := by
  intro H S T
  have hψ3 := smoothPhaseFieldOn_of_le (by norm_num : (3 : ℕ∞ω) ≤ 5) hψ
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ
  have hu3 := hu.of_le (by norm_num : (3 : ℕ∞ω) ≤ 5)
  have hu2 := hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  have hu1 := hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 5)
  have hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2) := hΓ5.of_le (by norm_num)
  have hH := hasVariationalDerivOn_chnsHamiltonian (a := a) (lam_u := lam_u) hΩ hψ2 hρ hu1 hΓ
    he_int hcap_u_int
  have hS := hasVariationalDerivOn_chnsEntropy (a := a) (lam_s := lam_s) hΩ hψ2 hρ hΓ hσ_int
    hcap_s_int
  have hId_eq := che_evolution_weak_eq (a := a) (lam_u := lam_u) (lam_s := lam_s) hΩ hψ3 hρ hu3
    hΓ hΓ3 he_int hcap_u_int ho hto
  rcases contDiffOn_chnsChemPot_three (a := a) (lam_u := lam_u) (lam_s := lam_s) hΩ hψ hρ hu
    hΓ hΓ5 with ⟨hT4, hμ3⟩
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu3 with ⟨hv2, _, _, _⟩
  have hv2' : ContDiffOn ℝ 2 (chnsHamiltonianDeriv a lam_u Γ u ψHat).1 Ω :=
    hv2.congr fun x _ ↦ by rw [chnsHamiltonianDeriv_fst, geHamiltonianDeriv_fst]
  have hμ_cr := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ2 hρ hu2 hΓ
  have hDiss_eq : chnsFourBracket Ω η ζ κ D T a lam_s Γ o H S H ψHat =
      l2Pairing Ω (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T
        (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
        (chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat)) ξo := by
    rw [chnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T a lam_s Γ ho hH hS hH]
    exact chnsFourBracketFromDerivs_eq_l2Pairing hΩ hψ3 hρ hΓ hΓ3 hη hζ hκ hD
      (hT4.of_le (by norm_num)) hv2' hμ3 hT0 hto fun x hx ↦
      ⟨by rw [chnsChainRuleDeriv_apply], hμ_cr x hx, by rw [chnsChainRuleDeriv_apply]⟩
  have hId_cont := continuousPhaseFieldOn_cheHamiltonianField (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ3 hρ hu3 hΓ hΓ3
  have hDiss_cont := continuousPhaseFieldOn_chnsDissipativeField (a := a) (lam_s := lam_s) hΩ hψ2 hρ
    hΓ hη hζ hκ hD (hT4.of_le (by norm_num)) hv2' hμ3 hT0
  rw [hId_eq, hDiss_eq, ← l2Pairing_add_left hΩ hId_cont hDiss_cont hto, chnsTotalField_def]

/-- Metriplectic 2-bracket weak evolution form at unit global temperature `𝒯 = 1`:
`{o, H^a - S^a}^a - (o, H^a - S^a)^a_{H^a} = ⟨chnsTotalField, ξo⟩`. -/
theorem chns_twoBracket_evolution_weak_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ}
    {κ D : Space3 → Space3 →L[ℝ] Space3} {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hT0 : ∀ x ∈ Ω, (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 2 D Ω)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    {o : PhaseSpace → ℝ} {ξo : PhaseSpace} (ho : HasVariationalDerivOn Ω o ψHat ξo)
    (hto : IsTestVariation Ω ξo) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let ℱ := helmholtzFunctional H S 1
    let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    chnsPoissonBracket a lam_s Γ Ω o ℱ ψHat -
        chnsTwoBracket Ω η ζ κ D T v μ a lam_s Γ o ℱ ψHat =
      l2Pairing Ω (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat) ξo := by
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ
  have hu2 := hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  dsimp only
  rw [chns_twoBracket_evolution_eq hΩ η ζ κ D hψ2 hρ hu2 hΓ he_int hcap_u_int hσ_int
    hcap_s_int ho]
  exact chns_evolution_weak_eq hΩ hψ hρ hu hΓ hΓ5 hT0 hη hζ hκ hD he_int hcap_u_int hσ_int
    hcap_s_int ho hto

private lemma hasVariationalDerivOn_l2Pairing_flow {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ψ δψ : PhaseSpace} (hψ : ContinuousPhaseFieldOn Ω ψ) (hδ : IsTestVariation Ω δψ) :
    HasVariationalDerivOn Ω (fun φ ↦ l2Pairing Ω φ δψ) ψ δψ := by
  rcases (isTestVariation_iff Ω δψ).mp hδ with ⟨hd1, hd2, hd3, hd4, _⟩
  rw [hasVariationalDerivOn_iff]
  refine ⟨(continuousPhaseFieldOn_iff Ω δψ).mpr ⟨hd1.continuous.continuousOn,
    hd2.continuous.continuousOn, hd3.continuous.continuousOn, hd4.continuous.continuousOn⟩,
    fun η hη ↦ ?_⟩
  rcases (isTestVariation_iff Ω η).mp hη with ⟨he1, he2, he3, he4, _⟩
  rw [show (fun ε : ℝ ↦ l2Pairing Ω (ψ + ε • η) δψ) =
      fun ε ↦ l2Pairing Ω ψ δψ + ε * l2Pairing Ω δψ η from funext fun ε ↦ by
    rw [l2Pairing_add_left hΩ hψ ((continuousPhaseFieldOn_iff Ω _).mpr
      ⟨he1.continuous.continuousOn.const_smul ε, he2.continuous.continuousOn.const_smul ε,
       he3.continuous.continuousOn.const_smul ε, he4.continuous.continuousOn.const_smul ε⟩) hδ,
      l2Pairing_smul_left, l2Pairing_comm Ω η δψ]]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (l2Pairing Ω δψ η)).const_add (l2Pairing Ω ψ δψ)

/-- Weak-to-strong equivalence (`main.tex:1506`): a continuous time derivative `ψHat_t` satisfies
`⟨ψHat_t, ξo⟩ = {o, H^a}^a + (o, H^a; S^a, H^a)^a` for all test observables `(o, ξo)` on open `Ω`
iff `ψHat_t = chnsTotalField ...` componentwise on `Ω`. -/
theorem chns_evolution_weak_iff {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {ψHat ψHat_t : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 Ω ψHat)
    (hψt : ContinuousPhaseFieldOn Ω ψHat_t) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hT0 : ∀ x ∈ Ω, (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 2 D Ω)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume) :
    let H := chnsHamiltonian a lam_u Γ u Ω
    let S := chnsEntropy a lam_s Γ Ω
    let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    (∀ (o : PhaseSpace → ℝ) (ξo : PhaseSpace),
        HasVariationalDerivOn Ω o ψHat ξo → IsTestVariation Ω ξo →
          l2Pairing Ω ψHat_t ξo =
            chnsPoissonBracket a lam_s Γ Ω o H ψHat +
              chnsFourBracket Ω η ζ κ D T a lam_s Γ o H S H ψHat) ↔
      ∀ x ∈ Ω, ψHat_t.1 x = (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).1 x ∧
        ψHat_t.2.1 x = (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 x ∧
        ψHat_t.2.2.1 x = (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.1 x ∧
        ψHat_t.2.2.2 x = (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.2 x := by
  intro H S T
  rcases (smoothPhaseFieldOn_iff 5 Ω ψHat).mp hψ with ⟨hs1, hs2, hs3, hs4⟩
  rcases (continuousPhaseFieldOn_iff Ω ψHat_t).mp hψt with ⟨ht1, ht2, ht3, ht4⟩
  have hψc : ContinuousPhaseFieldOn Ω ψHat := (continuousPhaseFieldOn_iff Ω ψHat).mpr
    ⟨hs1.continuousOn, hs2.continuousOn, hs3.continuousOn, hs4.continuousOn⟩
  have hXc := continuousPhaseFieldOn_chnsTotalField (a := a) (lam_u := lam_u) (lam_s := lam_s)
    hΩ hψ hρ hu hΓ hΓ5 hT0 hη hζ hκ hD
  rcases (continuousPhaseFieldOn_iff Ω _).mp hXc with ⟨hx1, hx2, hx3, hx4⟩
  constructor
  · intro hev
    have hz := eq_zero_on_of_l2Pairing_eq_zero hΩ ((continuousPhaseFieldOn_iff Ω _).mpr
        ⟨ht1.sub hx1, ht2.sub hx2, ht3.sub hx3, ht4.sub hx4⟩) fun δψ hδ ↦ by
      rw [l2Pairing_sub_left hΩ hψt hXc hδ,
        hev _ _ (hasVariationalDerivOn_l2Pairing_flow hΩ hψc hδ) hδ,
        chns_evolution_weak_eq hΩ hψ hρ hu hΓ hΓ5 hT0 hη hζ hκ hD he_int hcap_u_int hσ_int
          hcap_s_int (hasVariationalDerivOn_l2Pairing_flow hΩ hψc hδ) hδ, sub_self]
    exact fun x hx ↦ let ⟨e1, e2, e3, e4⟩ := hz x hx
      ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3, sub_eq_zero.mp e4⟩
  · intro hpt o ξo ho hto
    rw [chns_evolution_weak_eq hΩ hψ hρ hu hΓ hΓ5 hT0 hη hζ hκ hD he_int hcap_u_int hσ_int
      hcap_s_int ho hto]
    exact l2Pairing_congr_on hΩ (fun x hx ↦ (hpt x hx).1) (fun x hx ↦ (hpt x hx).2.1)
      (fun x hx ↦ (hpt x hx).2.2.1) (fun x hx ↦ (hpt x hx).2.2.2) ξo

/-- Smooth-boundary Gauss–Green CHNS evolution identity on a compact smooth domain `Ω ⊆ W` under
no-penetration, capillary Neumann, and zero dissipative boundary flux conditions on `frontier Ω`. -/
theorem chns_evolution_eq_of_isCompactSmoothDomain {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω W : Set Space3} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {η ζ : Space3 → ℝ} {κ D : Space3 → Space3 →L[ℝ] Space3}
    {ψHat ξo : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 W ψHat) (hρ : ∀ x ∈ W, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hT0 : ∀ x ∈ W, (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η W) (hζ : ContDiffOn ℝ 1 ζ W)
    (hκ : ContDiffOn ℝ 1 κ W) (hD : ContDiffOn ℝ 2 D W)
    (hξo : SmoothPhaseFieldOn 1 W ξo) (hξo4 : ContDiffOn ℝ 2 ξo.2.2.2 W)
    (hbc : ∀ x ∈ frontier Ω,
      let v := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
      let T := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
      let μ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
      let n := TauCeti.PDE.boundaryOutwardUnitNormal Ω x
      ⟪v x, n⟫ = 0 ∧ ⟪∇ Γ (∇ (fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y) x), n⟫ = 0 ∧
        viscousStress (η x) (ζ x) (fderiv ℝ v x) n = 0 ∧ ⟪D x (∇ μ x), n⟫ = 0 ∧
        ⟪κ x (∇ T x), n⟫ = 0) :
    let ξH := chnsHamiltonianDeriv a lam_u Γ u ψHat
    let T := ξH.2.2.2
    chnsBracketFromDerivs a lam_s Γ Ω ψHat ξo ξH +
        chnsFourBracketFromDerivs Ω η ζ κ D T a lam_s Γ ψHat
          ξo ξH (chnsEntropyDeriv a lam_s Γ ψHat) ξH =
      l2Pairing Ω (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat) ξo := by
  intro ξH T
  have hψ3 := smoothPhaseFieldOn_of_le (by norm_num : (3 : ℕ∞ω) ≤ 5) hψ
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ
  have hu3 := hu.of_le (by norm_num : (3 : ℕ∞ω) ≤ 5)
  have hu2 := hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  have hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2) := hΓ5.of_le (by norm_num)
  have hId := che_evolution_eq_of_isCompactSmoothDomain (a := a) (lam_u := lam_u) (lam_s := lam_s)
    hΩ hW hsub hψ3 hρ hu3 hΓ hΓ3 hξo hξo4
    (fun x hx ↦ by simpa only [chnsHamiltonianDeriv_fst] using (hbc x hx).1)
    (fun x hx ↦ (hbc x hx).2.1)
  rcases contDiffOn_chnsChemPot_three (a := a) (lam_u := lam_u) (lam_s := lam_s) hW hψ hρ hu
    hΓ hΓ5 with ⟨hT4, hμ3⟩
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu3 with ⟨hv2, _, _, _⟩
  have hv2' : ContDiffOn ℝ 2 ξH.1 W :=
    hv2.congr fun x _ ↦ by rw [chnsHamiltonianDeriv_fst, geHamiltonianDeriv_fst]
  have hμ_cr := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hW hψ2 hρ hu2 hΓ
  have hDiss := chnsFourBracketFromDerivs_eq_l2Pairing_of_isCompactSmoothDomain hΩ hW hsub hψ3 hρ
    hΓ hΓ3 hη hζ hκ hD (hT4.of_le (by norm_num)) hv2' hμ3 hT0 hξo hξo4
    (fun x hx ↦ ⟨by rw [chnsChainRuleDeriv_apply], hμ_cr x hx, by rw [chnsChainRuleDeriv_apply]⟩)
    (fun x hx ↦ ⟨(hbc x hx).2.2.1, (hbc x hx).2.2.2.1, (hbc x hx).2.2.2.2, (hbc x hx).2.1⟩)
  rcases (continuousPhaseFieldOn_iff W _).mp (continuousPhaseFieldOn_cheHamiltonianField (a := a)
    (lam_u := lam_u) (lam_s := lam_s) hW hψ3 hρ hu3 hΓ hΓ3) with ⟨hId1, hId2, hId3, hId4⟩
  rcases (continuousPhaseFieldOn_iff W _).mp (continuousPhaseFieldOn_chnsDissipativeField
    (a := a) (lam_s := lam_s) hW hψ2 hρ hΓ hη hζ hκ hD (hT4.of_le (by norm_num)) hv2' hμ3 hT0)
    with ⟨hD1, hD2, hD3, hD4⟩
  rcases (smoothPhaseFieldOn_iff 1 W ξo).mp hξo with ⟨ho1, ho2, ho3, ho4⟩
  have hId_int : IntegrableOn (fun x ↦
      ⟪(cheHamiltonianField a lam_u lam_s Γ u ψHat).1 x, ξo.1 x⟫ +
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.1 x * ξo.2.1 x +
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.1 x * ξo.2.2.1 x +
      (cheHamiltonianField a lam_u lam_s Γ u ψHat).2.2.2 x * ξo.2.2.2 x) Ω volume :=
    ((((hId1.inner ho1.continuousOn).add (hId2.mul ho2.continuousOn)).add
      (hId3.mul ho3.continuousOn)).add (hId4.mul ho4.continuousOn)).mono hsub
      |>.integrableOn_compact hΩ.isCompact
  have hD_int : IntegrableOn (fun x ↦
      ⟪(chnsDissipativeField η ζ κ D a lam_s Γ ψHat T ξH.1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat)).1 x, ξo.1 x⟫ +
      (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T ξH.1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat)).2.1 x * ξo.2.1 x +
      (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T ξH.1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat)).2.2.1 x * ξo.2.2.1 x +
      (chnsDissipativeField η ζ κ D a lam_s Γ ψHat T ξH.1
          (chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat)).2.2.2 x * ξo.2.2.2 x) Ω volume :=
    ((((hD1.inner ho1.continuousOn).add (hD2.mul ho2.continuousOn)).add
      (hD3.mul ho3.continuousOn)).add (hD4.mul ho4.continuousOn)).mono hsub
      |>.integrableOn_compact hΩ.isCompact
  rw [hId, hDiss, l2Pairing_def, l2Pairing_def, l2Pairing_def, ← integral_add hId_int hD_int]
  refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
  rw [chnsTotalField_fst, chnsTotalField_snd_fst, chnsTotalField_snd_snd_fst,
    chnsTotalField_snd_snd_snd, chnsDissipativeField_snd_fst, inner_add_left]
  ring

/-! ### 3. Strong CHNS PDEs for `a = 1` (`\eqref{Dpvt31}`–`\eqref{Dpst31}`) and
`a = 0` (`\eqref{Dpvt30}`–`\eqref{Dpst30}`) -/

/-- Strong `a = 1` CHNS momentum equation. -/
theorem chns_momentum_one_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    let T : Space3 → ℝ := fun y ↦ tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    let p : Space3 → ℝ := fun y ↦ pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    (chnsTotalField 1 lam_u lam_s Γ u η ζ κ D ψHat).1 x =
      -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x +
        ψHat.2.1 x • fderiv ℝ v x (v x) +
        divTensor (fun y ↦ p y • ContinuousLinearMap.id ℝ Space3 +
          outerProd ((ψHat.2.1 y * chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x) +
        divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
  dsimp only
  rw [chnsTotalField_fst, che_momentum_one_eq hΩ hψ hρ hu hΓ hΓ3 hx, chnsDissipativeField_fst,
    show (chnsHamiltonianDeriv 1 lam_u Γ u ψHat).1 = fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y from
      funext fun y ↦ chnsHamiltonianDeriv_fst ..]

/-- Strong `a = 1` CHNS velocity PDE (`\eqref{Dpvt31}`, `main.tex:1512`–`1517`). -/
theorem chns_velocity_one_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    let T : Space3 → ℝ := fun y ↦ tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    let p : Space3 → ℝ := fun y ↦ pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    chnsVelocityField 1 lam_u lam_s Γ u η ζ κ D ψHat x =
      -fderiv ℝ v x (v x) - (1 / ψHat.2.1 x) • divTensor (fun y ↦
        p y • ContinuousLinearMap.id ℝ Space3 +
          outerProd ((ψHat.2.1 y * chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) •
            ∇ Γ (∇ c y)) (∇ c y)) x +
        (1 / ψHat.2.1 x) • divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
  dsimp only
  rw [chnsVelocityField_apply, chnsTotalField_fst, chnsTotalField_snd_fst,
    chnsDissipativeField_fst, add_sub_right_comm, smul_add,
    ← cheVelocityField_apply, che_velocity_one_eq hΩ hψ hρ hu hΓ hΓ3 hx,
    show (chnsHamiltonianDeriv 1 lam_u Γ u ψHat).1 = fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y from
      funext fun y ↦ chnsHamiltonianDeriv_fst ..]

/-- Strong `a = 0` CHNS momentum equation. -/
theorem chns_momentum_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    let T : Space3 → ℝ := fun y ↦ tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    let p : Space3 → ℝ := fun y ↦ pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    (chnsTotalField 0 lam_u lam_s Γ u η ζ κ D ψHat).1 x =
      -(TauCeti.PDE.divVec (fun y ↦ ψHat.2.1 y • v y) x • v x +
        ψHat.2.1 x • fderiv ℝ v x (v x) +
        divTensor (fun y ↦
          (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) •
            ContinuousLinearMap.id ℝ Space3 +
          outerProd ((chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x) +
        divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
  dsimp only
  rw [chnsTotalField_fst, che_momentum_zero_eq hΩ hψ hρ hu hΓ hΓ3 hx, chnsDissipativeField_fst,
    show (chnsHamiltonianDeriv 0 lam_u Γ u ψHat).1 = fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y from
      funext fun y ↦ chnsHamiltonianDeriv_fst ..]

/-- Strong `a = 0` CHNS velocity PDE (`\eqref{Dpvt30}`, `main.tex:1542`–`1548`). -/
theorem chns_velocity_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 3 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2))
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let c : Space3 → ℝ := fun y ↦ ψHat.2.2.1 y / ψHat.2.1 y
    let T : Space3 → ℝ := fun y ↦ tempFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    let p : Space3 → ℝ := fun y ↦ pressFromU u (ψHat.2.1 y) (ψHat.2.2.2 y / ψHat.2.1 y) (c y)
    chnsVelocityField 0 lam_u lam_s Γ u η ζ κ D ψHat x =
      -fderiv ℝ v x (v x) - (1 / ψHat.2.1 x) • divTensor (fun y ↦
        (p y - chnsLamF lam_u lam_s (T y) * Γ (∇ c y) ^ 2 / 2) • ContinuousLinearMap.id ℝ Space3 +
        outerProd ((chnsLamF lam_u lam_s (T y) * Γ (∇ c y)) • ∇ Γ (∇ c y)) (∇ c y)) x +
        (1 / ψHat.2.1 x) • divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x := by
  dsimp only
  rw [chnsVelocityField_apply, chnsTotalField_fst, chnsTotalField_snd_fst,
    chnsDissipativeField_fst, add_sub_right_comm, smul_add,
    ← cheVelocityField_apply, che_velocity_zero_eq hΩ hψ hρ hu hΓ hΓ3 hx,
    show (chnsHamiltonianDeriv 0 lam_u Γ u ψHat).1 = fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y from
      funext fun y ↦ chnsHamiltonianDeriv_fst ..]

/-- Strong CHNS mass continuity PDE for general `a` (`\eqref{Dprt31}`, `\eqref{Dprt30}`). -/
theorem chns_density_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 x =
      -⟪v x, ∇ ψHat.2.1 x⟫ - ψHat.2.1 x * TauCeti.PDE.divVec v x := by
  rw [chnsTotalField_snd_fst]; exact che_density_eq hΩ hψ hρ hx

/-- Strong CHNS concentration diffusion PDE for general `a` (`\eqref{Dpct31}`, `\eqref{Dpct30}`). -/
theorem chns_conc_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 1 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y
    let T : Space3 → ℝ := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ : Space3 → ℝ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.1 x =
      -⟪v x, ∇ ψHat.2.2.1 x⟫ - ψHat.2.2.1 x * TauCeti.PDE.divVec v x +
        TauCeti.PDE.divVec (fun y ↦ D y (∇ μ y)) x := by
  rw [chnsTotalField_snd_snd_fst, che_conc_eq hΩ hψ hρ hx, chnsDissipativeField_snd_snd_fst]

/-- Strong CHNS total-entropy balance PDE for general `a` (`\eqref{Dpst31}`, `\eqref{Dpst30}`):
pushforward along `chnsCoordPushforwardVariation` cancels the capillary-diffusion cross term and
produces `∂_t σ^a_Total = -v·∇σ^a_Total - σ^a_Total ∇·v + ∇·(κ/T ∇T) + ṡ^{prod}`. -/
theorem chns_totalEntropy_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hD : ContDiffOn ℝ 2 D Ω) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T : Space3 → ℝ := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ : Space3 → ℝ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity a lam_s Γ ψHat
    cheTotalEntropyTimeDeriv a lam_s Γ ψHat (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat) x =
      -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x +
        TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫ := by
  intro v T μ σTot
  rcases (smoothPhaseFieldOn_iff 5 Ω ψHat).mp hψ with ⟨hm_cd, hρ_cd, hc_cd, _⟩
  have hρne : ∀ y ∈ Ω, ψHat.2.1 y ≠ 0 := fun y hy ↦ (hρ y hy).ne'
  have hU := hΩ.mem_nhds hx
  have hρ2 := hρ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  have hc2 := hc_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  have hm2 := hm_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  have hμ3 := (contDiffOn_chnsChemPot_three (a := a) (lam_u := lam_u) (lam_s := lam_s) hΩ hψ hρ
    hu hΓ hΓ5).2
  have hv2 : ContDiffOn ℝ 2 v Ω :=
    (((contDiffOn_const (c := (1 : ℝ))).div hρ2 hρne).smul hm2).congr fun y _ ↦
      chnsHamiltonianDeriv_fst ..
  let che := cheHamiltonianField a lam_u lam_s Γ u ψHat
  let diss := chnsDissipativeField η ζ κ D a lam_s Γ ψHat T v μ
  have hche2_d : DifferentiableAt ℝ che.2.1 x := by
    have hcd := (contDiffOn_divVec (k := 1) hΩ (hρ2.smul hv2)).neg
    have heq : che.2.1 = fun y ↦ -TauCeti.PDE.divVec (fun z ↦ ψHat.2.1 z • v z) y := funext fun y ↦
      by simp [che, cheHamiltonianField_snd_fst, geHamiltonianField_snd_fst, v]
    exact heq ▸ (hcd.contDiffAt hU).differentiableAt one_ne_zero
  have hche3_d : DifferentiableAt ℝ che.2.2.1 x := by
    have hcd := (contDiffOn_divVec (k := 1) hΩ (hc2.smul hv2)).neg
    have heq : che.2.2.1 = fun y ↦ -TauCeti.PDE.divVec (fun z ↦ ψHat.2.2.1 z • v z) y :=
      funext fun y ↦ by
        simp [che, cheHamiltonianField_snd_snd_fst, geHamiltonianField_snd_snd_fst, v]
    exact heq ▸ (hcd.contDiffAt hU).differentiableAt one_ne_zero
  have hdiss3_d : DifferentiableAt ℝ diss.2.2.1 x := by
    have hcd := contDiffOn_divVec (k := 1) hΩ (hD.clm_apply (contDiffOn_gradient (k := 2) hΩ hμ3))
    have heq : diss.2.2.1 = fun y ↦ TauCeti.PDE.divVec (fun z ↦ D z (∇ μ z)) y := funext fun y ↦
      chnsDissipativeField_snd_snd_fst ..
    exact heq ▸ (hcd.contDiffAt hU).differentiableAt one_ne_zero
  have hρ_d := (hρ_cd.contDiffAt hU).differentiableAt (by norm_num)
  have hc_d := (hc_cd.contDiffAt hU).differentiableAt (by norm_num)
  let w₁ : Space3 → ℝ := fun y ↦ che.2.2.1 y / ψHat.2.1 y -
    (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * che.2.1 y
  let w₂ : Space3 → ℝ := fun y ↦ diss.2.2.1 y / ψHat.2.1 y
  have hw1_d : DifferentiableAt ℝ w₁ x :=
    (diffAt_div_flow hche3_d hρ_d (hρne x hx)).sub
      ((diffAt_div_flow hc_d (hρ_d.pow 2) (pow_ne_zero 2 (hρne x hx))).mul hche2_d)
  have hw2_d : DifferentiableAt ℝ w₂ x := diffAt_div_flow hdiss3_d hρ_d (hρne x hx)
  have htot_w : (fun y ↦ (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.1 y / ψHat.2.1 y -
      (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) *
        (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 y) = fun y ↦ w₁ y + w₂ y := by
    ext y; simp only [w₁, w₂, chnsTotalField_snd_fst, chnsTotalField_snd_snd_fst]; ring
  have hw_add : ∇ (fun y ↦ (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.2.1 y /
      ψHat.2.1 y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) *
        (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat).2.1 y) x = ∇ w₁ x + ∇ w₂ x := by
    rw [htot_w]; exact gradient_add_of_diff hw1_d hw2_d
  have hsplit : cheTotalEntropyTimeDeriv a lam_s Γ ψHat
        (chnsTotalField a lam_u lam_s Γ u η ζ κ D ψHat) x =
      cheTotalEntropyTimeDeriv a lam_s Γ ψHat che x +
        (chnsCoordPushforwardVariation a lam_s Γ ψHat diss).2.2.2 x := by
    have hw1_eq : ∇ w₁ x = ∇ (fun y ↦ che.2.2.1 y * (ψHat.2.1 y)⁻¹ -
        (ψHat.2.1 y)⁻¹ ^ 2 * ψHat.2.2.1 y * che.2.1 y) x :=
      congr_arg (fun f ↦ ∇ f x) (funext fun y ↦ by dsimp only [w₁]; ring)
    rw [cheTotalEntropyTimeDeriv_apply, cheTotalEntropyTimeDeriv_apply,
      chnsCoordPushforwardVariation_apply, chnsCoordPushforwardVariation_apply,
      chnsCoordPushforwardVariation_apply]
    dsimp only
    rw [hw_add, hw1_eq,
      show ∇ (fun y ↦ diss.2.2.1 y / ψHat.2.1 y - (ψHat.2.2.1 y / ψHat.2.1 y ^ 2) * diss.2.1 y) x =
        ∇ w₂ x from congr_arg (fun f ↦ ∇ f x) (funext fun y ↦ by
          simp [w₂, diss, chnsDissipativeField_snd_fst]),
      chnsTotalField_snd_snd_snd, chnsTotalField_snd_fst,
      show diss.2.1 x = 0 from chnsDissipativeField_snd_fst ..]
    dsimp only [che, diss]; rw [inner_add_right]; ring
  have hdiss_eq : (chnsCoordPushforwardVariation a lam_s Γ ψHat diss).2.2.2 x =
      TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫ := by
    dsimp only [diss]; rw [chnsDissipativeField_def, chnsCoordPushforwardVariation_neg_inv,
      gnsDissipativeField_snd_snd_snd]
  have hid_eq := che_totalEntropy_eq (a := a) (lam_u := lam_u) (lam_s := lam_s) (u := u) hΩ
    (smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ) hρ hΓ hx
  have hv_fn : v = fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y :=
    funext fun y ↦ chnsHamiltonianDeriv_fst ..
  rw [hsplit, hid_eq, hdiss_eq]
  dsimp only [T, μ, σTot]; rw [hv_fn]; ring

/-- Specialization of `chns_totalEntropy_eq` to `a = 1` (`\eqref{Dpst31}`,
`main.tex:1530`–`1538`). -/
theorem chns_totalEntropy_one_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hD : ContDiffOn ℝ 2 D Ω) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := (chnsHamiltonianDeriv 1 lam_u Γ u ψHat).1
    let T : Space3 → ℝ := (chnsHamiltonianDeriv 1 lam_u Γ u ψHat).2.2.2
    let μ : Space3 → ℝ := chnsChemPot 1 Γ (chnsLamF lam_u lam_s) T u ψHat
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity 1 lam_s Γ ψHat
    cheTotalEntropyTimeDeriv 1 lam_s Γ ψHat (chnsTotalField 1 lam_u lam_s Γ u η ζ κ D ψHat) x =
      -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x +
        TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫ :=
  chns_totalEntropy_eq hΩ η ζ κ D hψ hρ hu hΓ hΓ5 hD hx

/-- Specialization of `chns_totalEntropy_eq` to `a = 0` (`\eqref{Dpst30}`,
`main.tex:1561`–`1570`). -/
theorem chns_totalEntropy_zero_eq {lam_u lam_s : ℝ} {Γ : Space3 → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {Ω : Set Space3} (hΩ : IsOpen Ω) (η ζ : Space3 → ℝ) (κ D : Space3 → Space3 →L[ℝ] Space3)
    {ψHat : PhaseSpace} (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hD : ContDiffOn ℝ 2 D Ω) {x : Space3} (hx : x ∈ Ω) :
    let v : Space3 → Space3 := (chnsHamiltonianDeriv 0 lam_u Γ u ψHat).1
    let T : Space3 → ℝ := (chnsHamiltonianDeriv 0 lam_u Γ u ψHat).2.2.2
    let μ : Space3 → ℝ := chnsChemPot 0 Γ (chnsLamF lam_u lam_s) T u ψHat
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity 0 lam_s Γ ψHat
    cheTotalEntropyTimeDeriv 0 lam_s Γ ψHat (chnsTotalField 0 lam_u lam_s Γ u η ζ κ D ψHat) x =
      -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x +
        TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫ :=
  chns_totalEntropy_eq hΩ η ζ κ D hψ hρ hu hΓ hΓ5 hD hx

/-- Metriplectic weak evolution of a smoothed total-entropy observable `∫_Ω φ σ^a_Total`
(`\eqref{Dpst31}`, `\eqref{Dpst30}`, `main.tex:1530`, `1561`). -/
theorem chns_totalEntropy_observable_eq {a lam_u lam_s : ℝ} {Γ : Space3 → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {Ω : Set Space3} (hΩ : IsOpen Ω) {η ζ : Space3 → ℝ}
    {κ D : Space3 → Space3 →L[ℝ] Space3} {ψHat : PhaseSpace}
    (hψ : SmoothPhaseFieldOn 5 Ω ψHat) (hρ : ∀ x ∈ Ω, 0 < ψHat.2.1 x)
    (hu : ContDiffOn ℝ 5 (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hΓ : IsAnisotropyFunction Γ) (hΓ5 : ContDiff ℝ 5 (fun q ↦ Γ q ^ 2))
    (hT0 : ∀ x ∈ Ω, (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2 x ≠ 0)
    (hη : ContDiffOn ℝ 1 η Ω) (hζ : ContDiffOn ℝ 1 ζ Ω)
    (hκ : ContDiffOn ℝ 1 κ Ω) (hD : ContDiffOn ℝ 2 D Ω)
    (he_int : IntegrableOn (fun x ↦
      energyDensity u (ψHat.1 x) (ψHat.2.1 x) (ψHat.2.2.1 x) (ψHat.2.2.2 x)) Ω volume)
    (hcap_u_int : IntegrableOn (chnsCapillaryDensity a lam_u Γ ψHat) Ω volume)
    (hσ_int : IntegrableOn ψHat.2.2.2 Ω volume)
    (hcap_s_int : IntegrableOn (chnsCapillaryDensity a lam_s Γ ψHat) Ω volume)
    {φ : Space3 → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω) :
    let v : Space3 → Space3 := (chnsHamiltonianDeriv a lam_u Γ u ψHat).1
    let T : Space3 → ℝ := (chnsHamiltonianDeriv a lam_u Γ u ψHat).2.2.2
    let μ : Space3 → ℝ := chnsChemPot a Γ (chnsLamF lam_u lam_s) T u ψHat
    let σTot : Space3 → ℝ := chnsTotalEntropyDensity a lam_s Γ ψHat
    let O := fun ψ' ↦ ∫ y in Ω, φ y * chnsTotalEntropyDensity a lam_s Γ ψ' y
    chnsPoissonBracket a lam_s Γ Ω O (chnsHamiltonian a lam_u Γ u Ω) ψHat +
        chnsFourBracket Ω η ζ κ D T a lam_s Γ O (chnsHamiltonian a lam_u Γ u Ω)
          (chnsEntropy a lam_s Γ Ω) (chnsHamiltonian a lam_u Γ u Ω) ψHat =
      ∫ x in Ω, φ x * (-⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x +
        TauCeti.PDE.divVec (fun y ↦ (1 / T y) • κ y (∇ T y)) x +
        (1 / T x ^ 2) * ⟪∇ T x, κ x (∇ T x)⟫ +
        (1 / T x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
        (1 / T x) * ⟪∇ μ x, D x (∇ μ x)⟫) := by
  intro v T μ σTot O
  have hψ3 := smoothPhaseFieldOn_of_le (by norm_num : (3 : ℕ∞ω) ≤ 5) hψ
  have hψ2 := smoothPhaseFieldOn_of_le (by norm_num : (2 : ℕ∞ω) ≤ 5) hψ
  have hu3 := hu.of_le (by norm_num : (3 : ℕ∞ω) ≤ 5)
  have hu2 := hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 5)
  have hΓ3 : ContDiff ℝ 3 (fun q ↦ Γ q ^ 2) := hΓ5.of_le (by norm_num)
  let ξφ : PhaseSpace := (0, 0, 0, φ)
  have hξφ_test : IsTestVariation Ω ξφ := (isTestVariation_iff Ω ξφ).mpr
    ⟨contDiff_const, contDiff_const, contDiff_const, hφ_cd, HasCompactSupport.zero,
     HasCompactSupport.zero, HasCompactSupport.zero, hφ_cs,
     by rw [show ξφ.1 = 0 from rfl, tsupport_zero]; exact Set.empty_subset _,
     by rw [show ξφ.2.1 = 0 from rfl, tsupport_zero]; exact Set.empty_subset _,
     by rw [show ξφ.2.2.1 = 0 from rfl, tsupport_zero]; exact Set.empty_subset _, hφ_sub⟩
  have hξφ_cont : ContinuousPhaseFieldOn Ω ξφ := (continuousPhaseFieldOn_iff Ω ξφ).mpr
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, hφ_cd.continuous.continuousOn⟩
  have hi (b : BoundedPhaseSpace) : IntegrableOn (fun x ↦ b.2.2.2 x * φ x) Ω volume :=
    ((b.2.2.2.continuous.mul hφ_cd.continuous).integrable_of_hasCompactSupport
      hφ_cs.mul_left).integrableOn
  let L : BoundedPhaseSpace →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun b ↦ ∫ x in Ω, b.2.2.2 x * φ x
      map_add' := fun b₁ b₂ ↦ by
        rw [← integral_add (hi b₁) (hi b₂)]
        exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
          simp only [Prod.snd_add, FunLike.coe_add, Pi.add_apply]; ring
      map_smul' := fun c b ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
          simp only [Prod.smul_snd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (∫ x in Ω, ‖φ x‖) fun b ↦ by
      have hφn : IntegrableOn (fun x ↦ ‖φ x‖) Ω volume :=
        (hφ_cd.continuous.norm.integrable_of_hasCompactSupport hφ_cs.norm).integrableOn
      calc ‖∫ x in Ω, b.2.2.2 x * φ x‖
          ≤ ∫ x in Ω, ‖b.2.2.2 x * φ x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, ‖b‖ * ‖φ x‖ := setIntegral_mono_on (hi b).norm (hφn.const_mul ‖b‖)
            hΩ.measurableSet fun x _ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((b.2.2.2.norm_coe_le_norm x).trans
                ((norm_snd_le b.2.2).trans ((norm_snd_le b.2).trans (norm_snd_le b))))
                (norm_nonneg _)
        _ = (∫ x in Ω, ‖φ x‖) * ‖b‖ := by rw [integral_const_mul, mul_comm]
  have hF_fd : HasFDerivAt (fun b : BoundedPhaseSpace ↦
      l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b) ξφ) L 0 := by
    rw [show (fun b : BoundedPhaseSpace ↦
        l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψHat + boundedToPhaseSpace b) ξφ) =
        fun b ↦ l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψHat) ξφ + L b from funext fun b ↦ by
      rw [l2Pairing_add_left hΩ (continuousPhaseFieldOn_chnsCoordEquiv hΩ hψ2 hρ hΓ)
        (by rw [continuousPhaseFieldOn_iff, boundedToPhaseSpace_apply]
            exact ⟨b.1.continuous.continuousOn, b.2.1.continuous.continuousOn,
              b.2.2.1.continuous.continuousOn, b.2.2.2.continuous.continuousOn⟩) hξφ_test]
      congr 1; simp [l2Pairing_def, boundedToPhaseSpace_apply, ξφ, L]]
    exact L.hasFDerivAt.const_add _
  have hO_vd : HasVariationalDerivOn Ω O ψHat (chnsPullbackDeriv a lam_s Γ ψHat ξφ) := by
    have hcomp := hasVariationalDerivOn_comp_chnsCoordEquiv (F := fun φ' ↦ l2Pairing Ω φ' ξφ)
      (a := a) (lam_s := lam_s) hΩ hψ2 hρ hξφ_cont ((hφ_cd.of_le (by simp)).contDiffOn) hΓ hF_fd
      fun b _ ↦ by
        simp only [L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, l2Pairing_def,
          boundedToPhaseSpace_apply, ξφ, Pi.zero_apply, inner_zero_left, zero_mul, zero_add]
        exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun _ ↦ mul_comm _ _)
    rwa [show (fun ψ' ↦ l2Pairing Ω (chnsCoordEquiv a lam_s Γ ψ') ξφ) = O from funext fun ψ' ↦ by
      simp only [O, l2Pairing_def, chnsCoordEquiv_apply, chnsTotalEntropyDensity_apply, ξφ,
        Pi.zero_apply, inner_zero_right, mul_zero, zero_add]
      exact congr_arg (fun f : Space3 → ℝ ↦ ∫ y in Ω, f y) (funext fun _ ↦ mul_comm _ _)] at hcomp
  have hH := hasVariationalDerivOn_chnsHamiltonian (a := a) (lam_u := lam_u) hΩ hψ2 hρ
    (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 5)) hΓ he_int hcap_u_int
  have hS := hasVariationalDerivOn_chnsEntropy (a := a) (lam_s := lam_s) hΩ hψ2 hρ hΓ hσ_int
    hcap_s_int
  rcases contDiffOn_chnsChemPot_three (a := a) (lam_u := lam_u) (lam_s := lam_s) hΩ hψ hρ hu
    hΓ hΓ5 with ⟨hT4, hμ3⟩
  rcases contDiffOn_geHamiltonianDeriv_and_press hψ2 hρ hu3 with ⟨hv2, _, _, _⟩
  have hv2' : ContDiffOn ℝ 2 v Ω :=
    hv2.congr fun x _ ↦ by dsimp only [v]; rw [chnsHamiltonianDeriv_fst, geHamiltonianDeriv_fst]
  have hμ_cr := chnsChainRuleDeriv_chnsHamiltonianDeriv_snd_snd_fst (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ2 hρ hu2 hΓ
  have hDiss_eq : chnsFourBracket Ω η ζ κ D T a lam_s Γ O (chnsHamiltonian a lam_u Γ u Ω)
        (chnsEntropy a lam_s Γ Ω) (chnsHamiltonian a lam_u Γ u Ω) ψHat =
      ∫ x in Ω, φ x * (gnsDissipativeField η ζ κ D T v μ).2.2.2 x := by
    let gH := (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.1
    have hdens_eq : ∀ x ∈ Ω,
        gnsFourBracketDensity η ζ κ D T x ξφ
            (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat))
            (0, 0, 0, 1)
            (chnsChainRuleDeriv a lam_s Γ ψHat (chnsHamiltonianDeriv a lam_u Γ u ψHat)) =
          gnsFourBracketDensity η ζ κ D T x ξφ (v, gH, μ, T) (0, 0, 0, 1) (v, gH, μ, T) := by
      intro x hx
      have hU := hΩ.mem_nhds hx
      have hcr_1 : (chnsChainRuleDeriv a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat)).1 = v := by
        rw [chnsChainRuleDeriv_apply]
      have hcr_4 : (chnsChainRuleDeriv a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.2 = T := by
        rw [chnsChainRuleDeriv_apply]
      have hgrad_cr : ∇ (chnsChainRuleDeriv a lam_s Γ ψHat
          (chnsHamiltonianDeriv a lam_u Γ u ψHat)).2.2.1 x = ∇ μ x :=
        gradient_congr_eventuallyEq (eventually_of_mem hU fun y hy ↦ hμ_cr y hy)
      rw [gnsFourBracketDensity_def, gnsFourBracketDensity_def, hcr_1, hcr_4, hgrad_cr]
    rw [chnsFourBracket_eq_of_hasVariationalDerivOn hΩ η ζ κ D T a lam_s Γ hO_vd hH hS hH,
      chnsFourBracketFromDerivs_eq_gns, chnsChainRuleDeriv_chnsPullbackDeriv,
      chnsChainRuleDeriv_chnsEntropyDeriv, gnsFourBracketFromDerivs_def,
      setIntegral_congr_fun hΩ.measurableSet hdens_eq,
      ← gnsFourBracketFromDerivs_def,
      gnsFourBracketFromDerivs_eq_l2Pairing hΩ hη hζ hκ (hD.of_le (by norm_num))
        (hT4.of_le (by norm_num)) hv2' (hμ3.of_le (by norm_num)) hT0 hξφ_test gH,
      l2Pairing_def]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      dsimp only [T, μ]
      simp only [ξφ, Pi.zero_apply, inner_zero_right, mul_zero, zero_add]
      rw [mul_comm]
  have hPB_eq := chnsPoissonBracket_totalEntropy_observable_eq (a := a) (lam_u := lam_u)
    (lam_s := lam_s) hΩ hψ3 hρ hu3 hΓ hΓ3 he_int hcap_u_int hφ_cd hφ_cs hφ_sub
  rcases (continuousPhaseFieldOn_iff Ω _).mp (continuousPhaseFieldOn_gnsDissipativeField hΩ hη hζ
    hκ (hD.of_le (by norm_num)) (hT4.of_le (by norm_num)) hv2' (hμ3.of_le (by norm_num)) hT0)
    with ⟨_, _, _, hg4⟩
  rcases (smoothPhaseFieldOn_iff 2 Ω ψHat).mp hψ2 with ⟨_, hρ2, hc2, hσ2⟩
  have hρne : ∀ x ∈ Ω, ψHat.2.1 x ≠ 0 := fun x hx ↦ (hρ x hx).ne'
  have hσTot_cd : ContDiffOn ℝ 2 σTot Ω := (hσ2.add ((((ContDiffOn.rpow_const_of_ne hρ2 hρne
    (p := a)).div_const 2).mul (contDiffOn_const (c := lam_s))).mul ((hΓ3.of_le (by norm_num :
    (2 : ℕ∞ω) ≤ 3)).contDiffOn.comp (contDiffOn_gradient (k := 2) hΩ ((hψ3 |>
    (smoothPhaseFieldOn_iff 3 Ω _).mp).2.2.1.div (hψ3 |> (smoothPhaseFieldOn_iff 3 Ω
    _).mp).2.1 hρne)) fun _ _ ↦ Set.mem_univ _))).congr fun _ _ ↦ by
      dsimp only [σTot]; exact chnsTotalEntropyDensity_apply ..
  have hid_c : ContinuousOn (fun x ↦ -⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x) Ω :=
    ((hv2'.continuousOn.inner (continuousOn_gradient_of_contDiffOn hΩ
      (hσTot_cd.of_le (by norm_num)))).neg).sub
      (hσTot_cd.continuousOn.mul (continuousOn_divVec_of_contDiffOn hΩ (hv2'.of_le (by norm_num))))
  rcases testSupp_spec hξφ_test with ⟨hK, hKc, hK_sub, hξ_zero⟩
  have hid_int : IntegrableOn (fun x ↦
      φ x * (-⟪v x, ∇ σTot x⟫ - σTot x * TauCeti.PDE.divVec v x)) Ω volume :=
    integrableOn_of_compact_subset hΩ hK hKc hK_sub (hφ_cd.continuous.continuousOn.mul hid_c)
      fun x hx ↦ by have hφ0 : φ x = 0 := (hξ_zero x hx).2.2.2; simp [hφ0]
  have hdiss_int : IntegrableOn (fun x ↦
      φ x * (gnsDissipativeField η ζ κ D T v μ).2.2.2 x) Ω volume :=
    integrableOn_of_compact_subset hΩ hK hKc hK_sub (hφ_cd.continuous.continuousOn.mul hg4)
      fun x hx ↦ by have hφ0 : φ x = 0 := (hξ_zero x hx).2.2.2; simp [hφ0]
  have hv_fn : v = fun y ↦ (1 / ψHat.2.1 y) • ψHat.1 y :=
    funext fun y ↦ chnsHamiltonianDeriv_fst ..
  rw [hv_fn] at hid_int
  rw [hPB_eq, hDiss_eq, ← integral_add hid_int hdiss_int]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  rw [gnsDissipativeField_snd_snd_snd]; dsimp only [T, μ, σTot]; rw [hv_fn]; ring

/-! ### 4. Joint Non-Vacuity on `chnsWitnessState` for the Total CHNS Flow -/

/-- Joint intended-domain non-vacuity check on `chnsWitnessState` (`B̄(0, 1) ⊂ B(0, 2)`) for the
full CHNS evolution field `chnsTotalField`: establishes continuity, no-penetration boundary
condition on `∂B̄(0, 1)`, weak metriplectic evolution, and pointwise strong `a = 1` and `a = 0`
CHNS PDEs (`\eqref{Dpvt31}`–`\eqref{Dpst30}`). -/
theorem chnsWitness_totalField_eq :
    let η : Space3 → ℝ := fun _ ↦ 1
    let ζ : Space3 → ℝ := fun _ ↦ 1
    let κ : Space3 → Space3 →L[ℝ] Space3 := fun _ ↦ ContinuousLinearMap.id ℝ Space3
    let D : Space3 → Space3 →L[ℝ] Space3 := fun _ ↦ ContinuousLinearMap.id ℝ Space3
    (∀ a ∈ ({(0 : ℝ), 1} : Set ℝ),
      ContinuousPhaseFieldOn chnsWitnessDomain (chnsTotalField a 1 (1 / 2) chnsWitnessAniso
        chnsWitnessInternalEnergy η ζ κ D chnsWitnessState) ∧
      (∀ (o : PhaseSpace → ℝ) (ξo : PhaseSpace),
        HasVariationalDerivOn chnsWitnessDomain o chnsWitnessState ξo →
        IsTestVariation chnsWitnessDomain ξo →
          chnsPoissonBracket a (1 / 2) chnsWitnessAniso chnsWitnessDomain o
              (chnsHamiltonian a 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessDomain)
              chnsWitnessState +
            chnsFourBracket chnsWitnessDomain η ζ κ D
              (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
                chnsWitnessState).2.2.2 a (1 / 2) chnsWitnessAniso o
              (chnsHamiltonian a 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessDomain)
              (chnsEntropy a (1 / 2) chnsWitnessAniso chnsWitnessDomain)
              (chnsHamiltonian a 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessDomain)
              chnsWitnessState =
            l2Pairing chnsWitnessDomain (chnsTotalField a 1 (1 / 2) chnsWitnessAniso
              chnsWitnessInternalEnergy η ζ κ D chnsWitnessState) ξo)) ∧
    (∀ x ∈ frontier chnsWitnessCompact,
      ⟪(chnsHamiltonianDeriv 1 1 chnsWitnessAniso chnsWitnessInternalEnergy
          chnsWitnessState).1 x,
        TauCeti.PDE.boundaryOutwardUnitNormal chnsWitnessCompact x⟫ = 0) ∧
    (∀ x ∈ chnsWitnessDomain,
      let v : Space3 → Space3 := fun y ↦ (1 / chnsWitnessState.2.1 y) • chnsWitnessState.1 y
      let T₁ : Space3 → ℝ :=
        (chnsHamiltonianDeriv 1 1 chnsWitnessAniso chnsWitnessInternalEnergy chnsWitnessState).2.2.2
      let p : Space3 → ℝ := fun y ↦ pressFromU chnsWitnessInternalEnergy (chnsWitnessState.2.1 y)
        (chnsWitnessState.2.2.2 y / chnsWitnessState.2.1 y)
        (chnsWitnessState.2.2.1 y / chnsWitnessState.2.1 y)
      let c : Space3 → ℝ := fun y ↦ chnsWitnessState.2.2.1 y / chnsWitnessState.2.1 y
      let μ₁ := chnsChemPot 1 chnsWitnessAniso (chnsLamF 1 (1 / 2)) T₁
        chnsWitnessInternalEnergy chnsWitnessState
      let μ₀ := chnsChemPot 0 chnsWitnessAniso (chnsLamF 1 (1 / 2)) T₁
        chnsWitnessInternalEnergy chnsWitnessState
      let σ₁ := chnsTotalEntropyDensity 1 (1 / 2) chnsWitnessAniso chnsWitnessState
      let σ₀ := chnsTotalEntropyDensity 0 (1 / 2) chnsWitnessAniso chnsWitnessState
      chnsVelocityField 1 1 (1 / 2) chnsWitnessAniso chnsWitnessInternalEnergy η ζ κ D
          chnsWitnessState x =
        -fderiv ℝ v x (v x) - (1 / chnsWitnessState.2.1 x) • divTensor (fun y ↦
          p y • ContinuousLinearMap.id ℝ Space3 +
          outerProd ((chnsWitnessState.2.1 y * chnsLamF 1 (1 / 2) (T₁ y) *
            chnsWitnessAniso (∇ c y)) • ∇ chnsWitnessAniso (∇ c y)) (∇ c y)) x +
          (1 / chnsWitnessState.2.1 x) •
            divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x ∧
      chnsVelocityField 0 1 (1 / 2) chnsWitnessAniso chnsWitnessInternalEnergy η ζ κ D
          chnsWitnessState x =
        -fderiv ℝ v x (v x) - (1 / chnsWitnessState.2.1 x) • divTensor (fun y ↦
          (p y - chnsLamF 1 (1 / 2) (T₁ y) * chnsWitnessAniso (∇ c y) ^ 2 / 2) •
            ContinuousLinearMap.id ℝ Space3 +
          outerProd ((chnsLamF 1 (1 / 2) (T₁ y) * chnsWitnessAniso (∇ c y)) •
            ∇ chnsWitnessAniso (∇ c y)) (∇ c y)) x +
          (1 / chnsWitnessState.2.1 x) •
            divTensor (fun y ↦ viscousStress (η y) (ζ y) (fderiv ℝ v y)) x ∧
      (chnsTotalField 1 1 (1 / 2) chnsWitnessAniso chnsWitnessInternalEnergy η ζ κ D
          chnsWitnessState).2.2.1 x =
        -⟪v x, ∇ chnsWitnessState.2.2.1 x⟫ -
          chnsWitnessState.2.2.1 x * TauCeti.PDE.divVec v x +
          TauCeti.PDE.divVec (fun y ↦ D y (∇ μ₁ y)) x ∧
      cheTotalEntropyTimeDeriv 1 (1 / 2) chnsWitnessAniso chnsWitnessState
          (chnsTotalField 1 1 (1 / 2) chnsWitnessAniso chnsWitnessInternalEnergy η ζ κ D
            chnsWitnessState) x =
        -⟪v x, ∇ σ₁ x⟫ - σ₁ x * TauCeti.PDE.divVec v x +
          TauCeti.PDE.divVec (fun y ↦ (1 / T₁ y) • κ y (∇ T₁ y)) x +
          (1 / T₁ x ^ 2) * ⟪∇ T₁ x, κ x (∇ T₁ x)⟫ +
          (1 / T₁ x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
          (1 / T₁ x) * ⟪∇ μ₁ x, D x (∇ μ₁ x)⟫ ∧
      cheTotalEntropyTimeDeriv 0 (1 / 2) chnsWitnessAniso chnsWitnessState
          (chnsTotalField 0 1 (1 / 2) chnsWitnessAniso chnsWitnessInternalEnergy η ζ κ D
            chnsWitnessState) x =
        -⟪v x, ∇ σ₀ x⟫ - σ₀ x * TauCeti.PDE.divVec v x +
          TauCeti.PDE.divVec (fun y ↦ (1 / T₁ y) • κ y (∇ T₁ y)) x +
          (1 / T₁ x ^ 2) * ⟪∇ T₁ x, κ x (∇ T₁ x)⟫ +
          (1 / T₁ x) * frobeniusInner (fderiv ℝ v x) (viscousStress (η x) (ζ x) (fderiv ℝ v x)) +
          (1 / T₁ x) * ⟪∇ μ₀ x, D x (∇ μ₀ x)⟫) := by
  intro η ζ κ D
  rcases chnsWitness_regularity with
    ⟨_, hψ5, hρ_gt, ⟨hΓ, hΓ5⟩, hu5, hT_gt, hv_bdry, _⟩
  have hdom : IsOpen chnsWitnessDomain := by rw [chnsWitnessDomain_def]; exact Metric.isOpen_ball
  have hρ_pos : ∀ x ∈ chnsWitnessDomain, 0 < chnsWitnessState.2.1 x := fun x hx ↦ by
    linarith [hρ_gt x hx]
  have hψ3 := smoothPhaseFieldOn_of_le (by norm_num : (3 : ℕ∞ω) ≤ 5) hψ5
  have hψ1 := smoothPhaseFieldOn_of_le (by norm_num : (1 : ℕ∞ω) ≤ 5) hψ5
  have hu3 := hu5.of_le (by norm_num : (3 : ℕ∞ω) ≤ 5)
  have hΓ3 : ContDiff ℝ 3 (fun q ↦ chnsWitnessAniso q ^ 2) := hΓ5.of_le (by norm_num)
  have hη : ContDiffOn ℝ 1 η chnsWitnessDomain := contDiffOn_const
  have hζ : ContDiffOn ℝ 1 ζ chnsWitnessDomain := contDiffOn_const
  have hκ : ContDiffOn ℝ 1 κ chnsWitnessDomain := contDiffOn_const
  have hD : ContDiffOn ℝ 2 D chnsWitnessDomain := contDiffOn_const
  have hT_eq01 : (chnsHamiltonianDeriv 0 1 chnsWitnessAniso chnsWitnessInternalEnergy
      chnsWitnessState).2.2.2 = (chnsHamiltonianDeriv 1 1 chnsWitnessAniso chnsWitnessInternalEnergy
      chnsWitnessState).2.2.2 := funext fun y ↦ by
    rw [chnsHamiltonianDeriv_snd_snd_snd, chnsHamiltonianDeriv_snd_snd_snd]
  have hv_fn (a : ℝ) : (chnsHamiltonianDeriv a 1 chnsWitnessAniso chnsWitnessInternalEnergy
      chnsWitnessState).1 = fun y ↦ (1 / chnsWitnessState.2.1 y) • chnsWitnessState.1 y :=
    funext fun y ↦ chnsHamiltonianDeriv_fst ..
  refine ⟨fun a _ ↦ ?_, fun x hx ↦ by rw [hv_bdry 1 x hx, inner_zero_left], fun x hx ↦ ?_⟩
  · have hT0 : ∀ x ∈ chnsWitnessDomain, (chnsHamiltonianDeriv a 1 chnsWitnessAniso
        chnsWitnessInternalEnergy chnsWitnessState).2.2.2 x ≠ 0 := fun x hx ↦ by
      linarith [hT_gt a x hx]
    have hK2 : IsCompact (Metric.closedBall (0 : Space3) 2) := isCompact_closedBall 0 2
    have hW3 : IsOpen (Metric.ball (0 : Space3) 3) := Metric.isOpen_ball
    have hdom_sub : chnsWitnessDomain ⊆ Metric.closedBall (0 : Space3) 2 := by
      rw [chnsWitnessDomain_def]; exact Metric.ball_subset_closedBall
    have hsub23 : Metric.closedBall (0 : Space3) 2 ⊆ Metric.ball (0 : Space3) 3 :=
      Metric.closedBall_subset_ball (by norm_num)
    have hcoord (i : Fin 3) : ContDiff ℝ 5 (fun y : Space3 ↦ y i) := by
      have heq : (fun y : Space3 ↦ y i) = fun y ↦ innerSL ℝ (stdBasis3 i) y :=
        funext fun y ↦ by simp [inner_stdBasis3_left]
      rw [heq]; exact (innerSL ℝ (stdBasis3 i)).contDiff.of_le le_top
    have hm_cd : ContDiff ℝ 5 chnsWitnessState.1 := by
      rw [chnsWitnessState_def]
      exact (contDiff_const.add ((hcoord 0).div_const 4)).smul
        ((contDiff_const.sub ((contDiff_id.inner ℝ contDiff_id).of_le le_top)).smul contDiff_const)
    have hρ_cd : ContDiff ℝ 5 chnsWitnessState.2.1 := by
      rw [chnsWitnessState_def]; exact contDiff_const.add ((hcoord 0).div_const 4)
    have hc_cd : ContDiff ℝ 5 chnsWitnessState.2.2.1 := by
      rw [chnsWitnessState_def]
      exact (contDiff_const.add ((hcoord 0).div_const 4)).mul
        ((hcoord 0).add (((hcoord 1).pow 2).div_const 4))
    have hσ_cd : ContDiff ℝ 5 chnsWitnessState.2.2.2 := by
      rw [chnsWitnessState_def]
      exact (contDiff_const.add ((hcoord 0).div_const 4)).mul
        (contDiff_const.add ((hcoord 2).div_const 4))
    have hρ_pos3 : ∀ y ∈ Metric.ball (0 : Space3) 3, 0 < chnsWitnessState.2.1 y := fun y hy ↦ by
      have h0 : |y 0| < 3 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y 0).trans_lt (by simpa using hy)
      have hl : -3 < y 0 := (abs_lt.mp h0).1
      rw [chnsWitnessState_def]; dsimp only; linarith
    have hρne3 : ∀ y ∈ Metric.ball (0 : Space3) 3, chnsWitnessState.2.1 y ≠ 0 :=
      fun y hy ↦ (hρ_pos3 y hy).ne'
    have hgradc : ContinuousOn
        (∇ (fun y ↦ chnsWitnessState.2.2.1 y / chnsWitnessState.2.1 y))
        (Metric.ball (0 : Space3) 3) :=
      continuousOn_gradient_of_contDiffOn hW3
        ((hc_cd.contDiffOn.of_le (by norm_num : (1 : ℕ∞ω) ≤ 5)).div
          (hρ_cd.contDiffOn.of_le (by norm_num : (1 : ℕ∞ω) ≤ 5)) hρne3)
    have hcap_int (lam : ℝ) :
        IntegrableOn (chnsCapillaryDensity a lam chnsWitnessAniso chnsWitnessState)
          chnsWitnessDomain volume := by
      have hcont : ContinuousOn (chnsCapillaryDensity a lam chnsWitnessAniso chnsWitnessState)
          (Metric.ball (0 : Space3) 3) := by
        refine ((((hρ_cd.continuous.continuousOn.rpow_const (p := a)
          fun y hy ↦ Or.inl (hρne3 y hy)).div_const 2).mul
          (continuousOn_const (c := lam))).mul
          ((hΓ5.continuous).comp_continuousOn hgradc)).congr fun y _ ↦ ?_
        rw [chnsCapillaryDensity_apply]; rfl
      exact ((hcont.mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
    have he_int : IntegrableOn (fun y ↦ energyDensity chnsWitnessInternalEnergy
        (chnsWitnessState.1 y) (chnsWitnessState.2.1 y) (chnsWitnessState.2.2.1 y)
        (chnsWitnessState.2.2.2 y)) chnsWitnessDomain volume := by
      have hcont : ContinuousOn (fun y ↦ energyDensity chnsWitnessInternalEnergy
          (chnsWitnessState.1 y) (chnsWitnessState.2.1 y) (chnsWitnessState.2.2.1 y)
          (chnsWitnessState.2.2.2 y)) (Metric.ball (0 : Space3) 3) := by
        refine (((hm_cd.continuous.continuousOn.norm.pow 2).div
          (continuousOn_const.mul hρ_cd.continuous.continuousOn)
          fun y hy ↦ mul_ne_zero two_ne_zero (hρne3 y hy)).add
          (hρ_cd.continuous.continuousOn.mul (hu5.continuousOn.comp
            (hρ_cd.continuous.continuousOn.prodMk
              ((hσ_cd.continuous.continuousOn.div hρ_cd.continuous.continuousOn hρne3).prodMk
                (hc_cd.continuous.continuousOn.div hρ_cd.continuous.continuousOn hρne3)))
            fun y hy ↦ hρ_pos3 y hy))).congr fun y _ ↦ by simp [energyDensity_def]
      exact ((hcont.mono hsub23).integrableOn_compact hK2).mono_set hdom_sub
    have hσ_int : IntegrableOn chnsWitnessState.2.2.2 chnsWitnessDomain volume :=
      (hσ_cd.continuous.continuousOn.integrableOn_compact hK2).mono_set hdom_sub
    refine ⟨continuousPhaseFieldOn_chnsTotalField hdom hψ5 hρ_pos hu5 hΓ hΓ5 hT0 hη hζ hκ hD,
      fun o ξo ho hto ↦ chns_evolution_weak_eq hdom hψ5 hρ_pos hu5 hΓ hΓ5 hT0 hη hζ hκ hD
        he_int (hcap_int 1) hσ_int (hcap_int (1 / 2)) ho hto⟩
  · have hs1 := chns_totalEntropy_one_eq (lam_u := 1) (lam_s := 1 / 2) hdom η ζ κ D hψ5 hρ_pos
      hu5 hΓ hΓ5 hD hx
    have hs0 := chns_totalEntropy_zero_eq (lam_u := 1) (lam_s := 1 / 2) hdom η ζ κ D hψ5 hρ_pos
      hu5 hΓ hΓ5 hD hx
    have hv1 := chns_velocity_one_eq (lam_u := 1) (lam_s := 1 / 2) hdom η ζ κ D hψ3 hρ_pos hu3
      hΓ hΓ3 hx
    have hv0 := chns_velocity_zero_eq (lam_u := 1) (lam_s := 1 / 2) hdom η ζ κ D hψ3 hρ_pos hu3
      hΓ hΓ3 hx
    dsimp only at hs1 hs0 hv1 hv0
    rw [hv_fn 1] at hs1
    rw [hv_fn 0, hT_eq01] at hs0
    simp only [← chnsHamiltonianDeriv_snd_snd_snd 1 1 chnsWitnessAniso
      chnsWitnessInternalEnergy chnsWitnessState] at hv1 hv0
    exact ⟨hv1, hv0, chns_conc_eq hdom η ζ κ D hψ1 hρ_pos hx, hs1, hs0⟩

end

end Papers.arxiv_2402_11116
