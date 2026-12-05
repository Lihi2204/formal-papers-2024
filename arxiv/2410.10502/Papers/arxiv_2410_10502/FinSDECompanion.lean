module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Equilibration

/-!
# Companion-Form Reduction and Interventions for Finite-Lag SDEs

Formalizes:
1. **Companion-form reduction (`appendices/A-difference-equations.tex`, line 142 fn. 2)**:
   any finite-memory `(p + 1)`-lag stochastic difference equation
   `X_t = f(X_{t-1}, ..., X_{t-p-1}) + g(X_{t-1}, ..., X_{t-p-1}) ⊙ ε_t` reduces to a first-order
   Markovian SDE `Z_t = F(Z_{t-1}) + G(Z_{t-1}) ⊙ ε̃_t` on the stacked state
   `Z_t = [X_t, X_{t-1}, ..., X_{t-p}]` (`FinSDE.toMarkovSDE`), as well as the geometrically
   weighted companion `FinSDE.toWeightedMarkovSDE` with coordinates `Z̃_t(k) = r^k • X_{t-k}`
   (recovering `toMarkovSDE` at `r = 1` and contracting shift rows by `r < 1` for multi-lag
   `p ≥ 1`).
2. **General `FinSDE` interventions (`Sections/03-model.tex`, Eq. `(eq:sde_intervention)`)**:
   `FinSDEIntervention`, causal-parent validity `FinSDEIntervention.Valid`, and exact solution
   bridges for `AdditiveIntervention` and `ForcingIntervention`.

## Main declarations

- `Papers.arxiv_2410_10502.FinSDE.toMarkovSDE`,
  `Papers.arxiv_2410_10502.FinSDE.toWeightedMarkovSDE`
- `Papers.arxiv_2410_10502.FinSDE.stackedProcess`,
  `Papers.arxiv_2410_10502.FinSDE.stackedWeightedProcess`,
  `Papers.arxiv_2410_10502.FinSDE.stackedNoise`
- `Papers.arxiv_2410_10502.FinSDE.toMarkovSDE_isSolution`,
  `Papers.arxiv_2410_10502.FinSDE.isSolution_of_toMarkovSDE`,
  `Papers.arxiv_2410_10502.FinSDE.toWeightedMarkovSDE_isSolution`,
  `Papers.arxiv_2410_10502.FinSDE.isSolution_of_toWeightedMarkovSDE`
- `Papers.arxiv_2410_10502.FinSDE.stackedClosedSet`,
  `Papers.arxiv_2410_10502.FinSDE.isClosed_stackedClosedSet`,
  `Papers.arxiv_2410_10502.FinSDE.stackedWeightedClosedSet`,
  `Papers.arxiv_2410_10502.FinSDE.isClosed_stackedWeightedClosedSet`
- `Papers.arxiv_2410_10502.FinSDE.continuousOn_toMarkovSDE`,
  `Papers.arxiv_2410_10502.FinSDE.continuousOn_toWeightedMarkovSDE`,
  `Papers.arxiv_2410_10502.FinSDE.stackedNoise_iid`
- `Papers.arxiv_2410_10502.FinSDEIntervention`,
  `Papers.arxiv_2410_10502.FinSDEIntervention.Valid`,
  `Papers.arxiv_2410_10502.FinSDEIntervention.IsSolution`
- `Papers.arxiv_2410_10502.AdditiveIntervention.toFinSDEIntervention`,
  `Papers.arxiv_2410_10502.ForcingIntervention.toFinSDEIntervention`

## Source correspondence

- `Sections/03-model.tex`: Section 3.1 (lines 11–19).
- `appendices/A-difference-equations.tex`: Section A.4
  (`\label{thm:sdetodistribution}` fn. 2, line 142).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators Papers.arxiv_2410_10502

namespace Papers.arxiv_2410_10502

section FinSDEToMarkovSDE

/-- State-stacking companion reduction (`appendices/A-difference-equations.tex`, line 142 fn. 2):
represents a `(p + 1)`-lag `FinSDE ι (p + 1)` as a first-order `MarkovSDE` on
`EuclideanSpace ℝ (Fin (p + 1) × ι)` with coordinates `Z_t = [X_t, X_{t-1}, ..., X_{t-p}]`. -/
def FinSDE.toMarkovSDE {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1)) :
    MarkovSDE (Fin (p + 1) × ι) where
  drift z := WithLp.toLp 2 fun pki : Fin (p + 1) × ι ↦
    if _h0 : pki.1.1 = 0 then
      D.drift (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ z (k, i)) pki.2
    else z (⟨pki.1.1 - 1, by omega⟩, pki.2)
  diffusion z := WithLp.toLp 2 fun pki : Fin (p + 1) × ι ↦
    if _h0 : pki.1.1 = 0 then
      D.diffusion (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ z (k, i)) pki.2
    else 0

/-- Stacked trajectory `Z_t = [X_t, X_{t-1}, ..., X_{t-p}]` associated with `X`. -/
def FinSDE.stackedProcess {ι Ω : Type*} (p : ℕ) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (p + 1) × ι) :=
  WithLp.toLp 2 fun pki ↦ X ((t : ℤ) - (pki.1 : ℕ)) ω pki.2

/-- Stacked innovation process embedding `ε t` into slot `0` of `Fin (p + 1) × ι`. -/
def FinSDE.stackedNoise {ι Ω : Type*} (p : ℕ) (ε : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin (p + 1) × ι) :=
  WithLp.toLp 2 fun pki ↦ if pki.1 = 0 then ε t ω pki.2 else 0

lemma FinSDE.toMarkovSDE_drift_apply {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1))
    (z : EuclideanSpace ℝ (Fin (p + 1) × ι)) (pki : Fin (p + 1) × ι) :
    D.toMarkovSDE.drift z pki =
      if _h0 : pki.1.1 = 0 then
        D.drift (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ z (k, i)) pki.2
      else z (⟨pki.1.1 - 1, by omega⟩, pki.2) := rfl

lemma FinSDE.toMarkovSDE_diffusion_apply {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1))
    (z : EuclideanSpace ℝ (Fin (p + 1) × ι)) (pki : Fin (p + 1) × ι) :
    D.toMarkovSDE.diffusion z pki =
      if _h0 : pki.1.1 = 0 then
        D.diffusion (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ z (k, i)) pki.2
      else 0 := rfl

lemma FinSDE.stackedProcess_apply {ι Ω : Type*} (p : ℕ) (X : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (pki : Fin (p + 1) × ι) :
    FinSDE.stackedProcess p X t ω pki = X ((t : ℤ) - (pki.1 : ℕ)) ω pki.2 := rfl

lemma FinSDE.stackedNoise_apply {ι Ω : Type*} (p : ℕ) (ε : ℤ → Ω → EuclideanSpace ℝ ι)
    (t : ℤ) (ω : Ω) (pki : Fin (p + 1) × ι) :
    FinSDE.stackedNoise p ε t ω pki = if pki.1 = 0 then ε t ω pki.2 else 0 := rfl

/-- Companion reduction preserves solutions (`appendices/A-difference-equations.tex`, line 142
fn. 2): if `X` solves `D`, then `stackedProcess p X` solves `D.toMarkovSDE` driven by
`stackedNoise p ε`. -/
theorem FinSDE.toMarkovSDE_isSolution {ι Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (D : FinSDE ι (p + 1)) {P : Measure Ω} {X ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (hsol : D.IsSolution P X ε) :
    D.toMarkovSDE.IsSolution P (FinSDE.stackedProcess p X)
      (fun t : ℕ ↦ FinSDE.stackedNoise p ε t) := by
  intro t
  filter_upwards [hsol ((t : ℤ) + 1)] with ω hω
  ext ⟨⟨k, hk⟩, i⟩
  cases k with
  | zero =>
    have hhist : (fun m : Fin (p + 1) ↦ WithLp.toLp 2 fun j ↦
        (FinSDE.stackedProcess p X t ω) (m, j)) =
        fun m : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((m : ℕ) + 1 : ℤ)) ω := by
      ext m j
      have hid : ((t : ℤ) + 1) - ((m : ℕ) + 1 : ℤ) = (t : ℤ) - (m : ℕ) := by omega
      simp only [FinSDE.stackedProcess, WithLp.ofLp_toLp, hid]
    have hstep := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hω
    have h0 : (⟨0, hk⟩ : Fin (p + 1)) = 0 := rfl
    have hidx : ((t + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (t : ℤ) + 1 := by omega
    change (FinSDE.stackedProcess p X (t + 1) ω) (⟨0, hk⟩, i) =
      D.drift (fun m ↦ WithLp.toLp 2 fun j ↦ (FinSDE.stackedProcess p X t ω) (m, j)) i +
        D.diffusion (fun m ↦ WithLp.toLp 2 fun j ↦ (FinSDE.stackedProcess p X t ω) (m, j)) i *
          (FinSDE.stackedNoise p ε (t + 1) ω) (⟨0, hk⟩, i)
    rw [hhist]
    simpa [FinSDE.stackedProcess, FinSDE.stackedNoise, h0, hidx] using hstep
  | succ r =>
    have h0 : (⟨r + 1, hk⟩ : Fin (p + 1)) ≠ 0 := fun h ↦
      Nat.succ_ne_zero r (congrArg Fin.val h)
    have hidx : ((t + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = (t : ℤ) - (r : ℕ) := by omega
    simp only [FinSDE.stackedProcess, FinSDE.toMarkovSDE, FinSDE.stackedNoise,
      PiLp.add_apply, hadamard_apply, WithLp.ofLp_toLp, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, Nat.add_sub_cancel, h0, ↓reduceIte, mul_zero, add_zero]
    exact congrArg (fun s : ℤ ↦ (X s ω) i) hidx

/-- Reverse companion equivalence (`appendices/A-difference-equations.tex`, line 142 fn. 2): any
solution `Z` of `D.toMarkovSDE` driven by `stackedNoise p ε` recovers the original `(p + 1)`-lag
`FinSDE` recurrence for all times `t ≥ 1`. -/
theorem FinSDE.isSolution_of_toMarkovSDE {ι Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (D : FinSDE ι (p + 1)) {P : Measure Ω} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1) × ι)}
    {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (hsol : D.toMarkovSDE.IsSolution P Z (fun t : ℕ ↦ FinSDE.stackedNoise p ε t)) :
    let X : ℤ → Ω → EuclideanSpace ℝ ι := fun t ω ↦
      if _h0 : 0 ≤ t then WithLp.toLp 2 fun i ↦ Z t.toNat ω (0, i)
      else if _hp : -(p : ℤ) ≤ t then
        WithLp.toLp 2 fun i ↦ Z 0 ω (⟨(-t).toNat, by omega⟩, i)
      else 0
    ∀ t : ℕ, ∀ᵐ ω ∂P,
      X ((t : ℤ) + 1) ω =
        D.drift (fun k : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)) ω) +
          D.diffusion (fun k : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)) ω) ⊙
            ε ((t : ℤ) + 1) ω := by
  intro X
  have hshift : ∀ t : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin (p + 1),
      X ((t : ℤ) - (k : ℕ)) ω = WithLp.toLp 2 fun i ↦ Z t ω (k, i) := by
    intro t; induction t with
    | zero =>
      refine ae_of_all P fun ω ⟨k, hk⟩ ↦ ?_
      cases k with
      | zero => ext i; simp [X]
      | succ r =>
        have hn0 : ¬ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) - ((⟨r + 1, hk⟩ : Fin (p + 1)) : ℕ) := by
          simp; omega
        have hge : -(p : ℤ) ≤ ((0 : ℕ) : ℤ) - ((⟨r + 1, hk⟩ : Fin (p + 1)) : ℕ) := by
          simp; omega
        have hfin : (⟨(-(((0 : ℕ) : ℤ) - ((⟨r + 1, hk⟩ : Fin (p + 1)) : ℕ))).toNat,
            by omega⟩ : Fin (p + 1)) = ⟨r + 1, hk⟩ :=
          Fin.ext (by simp)
        ext i
        dsimp only [X]
        rw [dite_eq_right hn0, dite_eq_left hge]
        exact congrArg (fun k' ↦ (Z 0 ω) (k', i)) hfin
    | succ t ih =>
      filter_upwards [ih, hsol t] with ω hih hstep ⟨k, hk⟩
      cases k with
      | zero =>
        have hge : (0 : ℤ) ≤ ((t + 1 : ℕ) : ℤ) - ((⟨0, hk⟩ : Fin (p + 1)) : ℕ) := by
          simp; omega
        have hto : (((t + 1 : ℕ) : ℤ) - ((⟨0, hk⟩ : Fin (p + 1)) : ℕ)).toNat = t + 1 := by
          simp
        ext i
        dsimp only [X]
        rw [dite_eq_left hge, hto]
        rfl
      | succ r =>
        have heq_t : ((t + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = (t : ℤ) - (r : ℕ) := by omega
        have h0 : (⟨r + 1, hk⟩ : Fin (p + 1)) ≠ 0 := fun h ↦
          Nat.succ_ne_zero r (congrArg Fin.val h)
        have hstep_i (i : ι) := congrArg
          (fun v : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ v (⟨r + 1, hk⟩, i)) hstep
        have hx_i (i : ι) := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hih ⟨r, by omega⟩)
        ext i
        have hi_s := hstep_i i
        simp only [FinSDE.toMarkovSDE, PiLp.add_apply, hadamard_apply, FinSDE.stackedNoise,
          h0, ↓reduceIte, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel, mul_zero, add_zero] at hi_s
        change (X (((t + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) ω) i = (Z (t + 1) ω) (⟨r + 1, hk⟩, i)
        rw [heq_t]
        simpa [WithLp.ofLp_toLp, hi_s] using hx_i i
  intro t
  filter_upwards [hshift t, hsol t] with ω hω hstep
  have hhist : (fun k : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)) ω) =
      fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i ↦ Z t ω (k, i) := by
    ext k i
    have hk_eq : ((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ) = (t : ℤ) - (k : ℕ) := by omega
    rw [hk_eq, hω k]
  ext i
  have hge : (0 : ℤ) ≤ (t : ℤ) + 1 := by omega
  have htoNat : ((t : ℤ) + 1).toNat = t + 1 := by omega
  have hstep_i := congrArg (fun v : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ v (0, i)) hstep
  simp only [FinSDE.toMarkovSDE, PiLp.add_apply, hadamard_apply, FinSDE.stackedNoise,
    ↓reduceDIte, ↓reduceIte, Fin.val_zero, Nat.cast_add, Nat.cast_one] at hstep_i
  simp only [X, hge, ↓reduceDIte, htoNat, WithLp.ofLp_toLp, hhist, PiLp.add_apply, hadamard_apply]
  exact hstep_i

/-- Stacked closed subset `(Fin (p + 1) → Xset)` for companion-form `FinSDE` invariant sets. -/
def FinSDE.stackedClosedSet {ι : Type*} (p : ℕ) (Xset : Set (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ (Fin (p + 1) × ι)) :=
  {z | ∀ k : Fin (p + 1), (WithLp.toLp 2 fun i ↦ z (k, i)) ∈ Xset}

theorem FinSDE.isClosed_stackedClosedSet {ι : Type*} {p : ℕ}
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) :
    IsClosed (FinSDE.stackedClosedSet p Xset) := by
  have hcont (k : Fin (p + 1)) : Continuous
      fun z : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ (WithLp.toLp 2 fun i ↦ z (k, i)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (k, i)).continuous)
  have heq : FinSDE.stackedClosedSet p Xset =
      ⋂ k : Fin (p + 1), (fun z ↦ WithLp.toLp 2 fun i ↦ z (k, i)) ⁻¹' Xset := by
    ext z; simp [FinSDE.stackedClosedSet]
  rw [heq]
  exact isClosed_iInter fun k ↦ hX.preimage (hcont k)

/-- Companion `toMarkovSDE` preserves `ContinuousOn` of `drift` and `diffusion`. -/
theorem FinSDE.continuousOn_toMarkovSDE {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1))
    {Xset : Set (EuclideanSpace ℝ ι)}
    (hdrift : ContinuousOn D.drift (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset))
    (hdiff : ContinuousOn D.diffusion (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset)) :
    ContinuousOn D.toMarkovSDE.drift (FinSDE.stackedClosedSet p Xset) ∧
      ContinuousOn D.toMarkovSDE.diffusion (FinSDE.stackedClosedSet p Xset) := by
  let unpack : EuclideanSpace ℝ (Fin (p + 1) × ι) → Fin (p + 1) → EuclideanSpace ℝ ι :=
    fun z k ↦ WithLp.toLp 2 fun i ↦ z (k, i)
  have hunpack_cont : Continuous unpack :=
    continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (k, i)).continuous)
  have hunpack_maps : Set.MapsTo unpack (FinSDE.stackedClosedSet p Xset)
      (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset) := fun z hz k _ ↦ hz k
  constructor
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro ⟨⟨k, hk⟩, i⟩
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hdrift.comp hunpack_cont.continuousOn hunpack_maps)
    · simp only [h0, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) ((⟨k - 1, by omega⟩ : Fin (p + 1)), i)).continuous
        |>.continuousOn
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro ⟨⟨k, hk⟩, i⟩
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hdiff.comp hunpack_cont.continuousOn hunpack_maps)
    · simp only [h0, ↓reduceDIte]
      exact continuous_const.continuousOn

/-- Lifting i.i.d. `L²` innovations `ε : ℤ → Ω → EuclideanSpace ℝ ι` to `FinSDE.stackedNoise`
for Lasota's theorem. -/
theorem FinSDE.stackedNoise_iid {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (p : ℕ) {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (hind : iIndepFun ε P) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P)
    (hL2 : MemLp (ε 0) 2 P) :
    iIndepFun (fun t : ℕ ↦ FinSDE.stackedNoise p ε t) P ∧
      (∀ t : ℕ, IdentDistrib (FinSDE.stackedNoise p ε t) (FinSDE.stackedNoise p ε 0) P P) ∧
      MemLp (FinSDE.stackedNoise p ε 0) 2 P := by
  let Llin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + 1) × ι) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun pki ↦ if pki.1 = 0 then v pki.2 else 0
      map_add' := fun x y ↦ by ext ⟨k, i⟩; by_cases hk : k = 0 <;> simp [hk]
      map_smul' := fun c x ↦ by ext ⟨k, i⟩; by_cases hk : k = 0 <;> simp [hk] }
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin (p + 1) × ι) :=
    Llin.toContinuousLinearMap
  have hcomp (t : ℕ) : FinSDE.stackedNoise p ε t = L ∘ ε (t : ℤ) := rfl
  have hcomp0 : FinSDE.stackedNoise p ε 0 = L ∘ ε 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (hind.precomp Nat.cast_injective).comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  · intro t; rw [hcomp t, hcomp0]; exact (hident (t : ℤ)).comp L.continuous.measurable
  · rw [hcomp0]; exact L.comp_memLp' hL2

/-- The Bochner integral of `FinSDE.stackedNoise p ε 0` vanishes whenever `ε 0` is integrable
with mean zero. -/
lemma FinSDE.integral_stackedNoise_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (p : ℕ) {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (hL1 : Integrable (ε 0) P) (hmean : ∫ ω, ε 0 ω ∂P = 0) :
    ∫ ω, FinSDE.stackedNoise p ε 0 ω ∂P = 0 := by
  let Llin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + 1) × ι) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun pki ↦ if pki.1 = 0 then v pki.2 else 0
      map_add' := fun x y ↦ by ext ⟨k, i⟩; by_cases hk : k = 0 <;> simp [hk]
      map_smul' := fun c x ↦ by ext ⟨k, i⟩; by_cases hk : k = 0 <;> simp [hk] }
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin (p + 1) × ι) :=
    Llin.toContinuousLinearMap
  have hcomp0 : FinSDE.stackedNoise p ε 0 = fun ω ↦ L (ε 0 ω) := rfl
  rw [hcomp0, L.integral_comp_comm hL1, hmean, map_zero]

/-- `FinSDE.stackedNoise p ε t ω` has the same Euclidean norm as `ε t ω`. -/
lemma FinSDE.norm_stackedNoise {ι Ω : Type*} [Fintype ι] (p : ℕ)
    (ε : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) :
    ‖FinSDE.stackedNoise p ε t ω‖ = ‖ε t ω‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [FinSDE.stackedNoise_apply]

/-- Geometrically weighted companion-form reduction (`appendices/A-difference-equations.tex`,
line 142 fn. 2): represents a `(p + 1)`-lag `FinSDE ι (p + 1)` as a first-order `MarkovSDE` on
`EuclideanSpace ℝ (Fin (p + 1) × ι)` with lag-scaled coordinates `Z̃_t(k) = r^k • X_{t-k}`. At
`r = 1` this recovers `D.toMarkovSDE`; for `0 < r < 1` the shift rows scale by `r < 1`, enabling
strict `L¹` / Lipschitz contraction when `p ≥ 1`. -/
def FinSDE.toWeightedMarkovSDE {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1)) (r : ℝ) :
    MarkovSDE (Fin (p + 1) × ι) where
  drift z := WithLp.toLp 2 fun pki : Fin (p + 1) × ι ↦
    if _h0 : pki.1.1 = 0 then
      D.drift
        (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) pki.2
    else r * z (⟨pki.1.1 - 1, by omega⟩, pki.2)
  diffusion z := WithLp.toLp 2 fun pki : Fin (p + 1) × ι ↦
    if _h0 : pki.1.1 = 0 then
      D.diffusion
        (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) pki.2
    else 0

/-- Geometrically weighted stacked trajectory `Z̃_t(k, i) = r^k * X_{t-k}(i)`. Since `r^0 = 1`,
slot `0` coincides with `X_t` for every `r : ℝ`. -/
def FinSDE.stackedWeightedProcess {ι Ω : Type*} (p : ℕ) (r : ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (p + 1) × ι) :=
  WithLp.toLp 2 fun pki ↦ r ^ (pki.1 : ℕ) * X ((t : ℤ) - (pki.1 : ℕ)) ω pki.2

/-- Geometrically weighted stacked closed subset `{z | ∀ k, (r^k)⁻¹ • z_k ∈ Xset}`. -/
def FinSDE.stackedWeightedClosedSet {ι : Type*} (p : ℕ) (r : ℝ)
    (Xset : Set (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ (Fin (p + 1) × ι)) :=
  {z | ∀ k : Fin (p + 1), (WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) ∈ Xset}

lemma FinSDE.toWeightedMarkovSDE_drift_apply {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1))
    (r : ℝ) (z : EuclideanSpace ℝ (Fin (p + 1) × ι)) (pki : Fin (p + 1) × ι) :
    (D.toWeightedMarkovSDE r).drift z pki =
      if _h0 : pki.1.1 = 0 then
        D.drift
          (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) pki.2
      else r * z (⟨pki.1.1 - 1, by omega⟩, pki.2) := rfl

lemma FinSDE.toWeightedMarkovSDE_diffusion_apply {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1))
    (r : ℝ) (z : EuclideanSpace ℝ (Fin (p + 1) × ι)) (pki : Fin (p + 1) × ι) :
    (D.toWeightedMarkovSDE r).diffusion z pki =
      if _h0 : pki.1.1 = 0 then
        D.diffusion
          (fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i : ι ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) pki.2
      else 0 := rfl

lemma FinSDE.stackedWeightedProcess_apply {ι Ω : Type*} (p : ℕ) (r : ℝ)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) (pki : Fin (p + 1) × ι) :
    FinSDE.stackedWeightedProcess p r X t ω pki =
      r ^ (pki.1 : ℕ) * X ((t : ℤ) - (pki.1 : ℕ)) ω pki.2 := rfl

lemma FinSDE.stackedWeightedClosedSet_mem {ι : Type*} {p : ℕ} {r : ℝ}
    {Xset : Set (EuclideanSpace ℝ ι)} {z : EuclideanSpace ℝ (Fin (p + 1) × ι)} :
    z ∈ FinSDE.stackedWeightedClosedSet p r Xset ↔
      ∀ k : Fin (p + 1), (WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) ∈ Xset :=
  Iff.rfl

/-- At `r = 1`, `D.toWeightedMarkovSDE 1` equals `D.toMarkovSDE`. -/
lemma FinSDE.toWeightedMarkovSDE_one {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1)) :
    D.toWeightedMarkovSDE 1 = D.toMarkovSDE := by
  ext z ⟨k, i⟩
  · simp [FinSDE.toWeightedMarkovSDE_drift_apply, FinSDE.toMarkovSDE_drift_apply]
  · simp [FinSDE.toWeightedMarkovSDE_diffusion_apply, FinSDE.toMarkovSDE_diffusion_apply]

/-- At `r = 1`, `FinSDE.stackedWeightedProcess p 1 X` equals `FinSDE.stackedProcess p X`. -/
lemma FinSDE.stackedWeightedProcess_one {ι Ω : Type*} (p : ℕ)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) :
    FinSDE.stackedWeightedProcess p 1 X = FinSDE.stackedProcess p X := by
  ext t ω pki
  simp [FinSDE.stackedWeightedProcess_apply, FinSDE.stackedProcess_apply]

/-- At `r = 1`, `FinSDE.stackedWeightedClosedSet p 1 Xset` equals `FinSDE.stackedClosedSet p Xset`.
-/
lemma FinSDE.stackedWeightedClosedSet_one {ι : Type*} (p : ℕ)
    (Xset : Set (EuclideanSpace ℝ ι)) :
    FinSDE.stackedWeightedClosedSet p 1 Xset = FinSDE.stackedClosedSet p Xset := by
  ext z
  simp [FinSDE.stackedWeightedClosedSet_mem, FinSDE.stackedClosedSet]

/-- Weighted companion reduction preserves solutions whenever `r ≠ 0`: if `X` solves `D`, then
`stackedWeightedProcess p r X` solves `D.toWeightedMarkovSDE r` driven by `stackedNoise p ε`. -/
theorem FinSDE.toWeightedMarkovSDE_isSolution {ι Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (D : FinSDE ι (p + 1)) {r : ℝ} (hr : r ≠ 0) {P : Measure Ω}
    {X ε : ℤ → Ω → EuclideanSpace ℝ ι} (hsol : D.IsSolution P X ε) :
    (D.toWeightedMarkovSDE r).IsSolution P (FinSDE.stackedWeightedProcess p r X)
      (fun t : ℕ ↦ FinSDE.stackedNoise p ε t) := by
  intro t
  filter_upwards [hsol ((t : ℤ) + 1)] with ω hω
  ext ⟨⟨k, hk⟩, i⟩
  cases k with
  | zero =>
    have hhist : (fun m : Fin (p + 1) ↦ WithLp.toLp 2 fun j ↦
        (r ^ (m : ℕ))⁻¹ * (FinSDE.stackedWeightedProcess p r X t ω) (m, j)) =
        fun m : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((m : ℕ) + 1 : ℤ)) ω := by
      ext m j
      have hid : ((t : ℤ) + 1) - ((m : ℕ) + 1 : ℤ) = (t : ℤ) - (m : ℕ) := by omega
      simp only [FinSDE.stackedWeightedProcess_apply]
      rw [inv_mul_cancel_left₀ (pow_ne_zero _ hr), hid]
    have hstep := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hω
    have h0 : (⟨0, hk⟩ : Fin (p + 1)) = 0 := rfl
    have hidx : ((t + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (t : ℤ) + 1 := by omega
    change (FinSDE.stackedWeightedProcess p r X (t + 1) ω) (⟨0, hk⟩, i) =
      D.drift (fun m ↦ WithLp.toLp 2 fun j ↦
          (r ^ (m : ℕ))⁻¹ * (FinSDE.stackedWeightedProcess p r X t ω) (m, j)) i +
        D.diffusion (fun m ↦ WithLp.toLp 2 fun j ↦
          (r ^ (m : ℕ))⁻¹ * (FinSDE.stackedWeightedProcess p r X t ω) (m, j)) i *
          (FinSDE.stackedNoise p ε (t + 1) ω) (⟨0, hk⟩, i)
    rw [hhist]
    simpa [FinSDE.stackedWeightedProcess_apply, FinSDE.stackedNoise_apply, h0, hidx] using hstep
  | succ s =>
    have h0 : (⟨s + 1, hk⟩ : Fin (p + 1)) ≠ 0 := fun h ↦
      Nat.succ_ne_zero s (congrArg Fin.val h)
    have hidx : ((t + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = (t : ℤ) - (s : ℕ) := by omega
    simp only [FinSDE.stackedWeightedProcess_apply, PiLp.add_apply, hadamard_apply,
      FinSDE.toWeightedMarkovSDE_drift_apply, FinSDE.toWeightedMarkovSDE_diffusion_apply,
      FinSDE.stackedNoise_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, h0, ↓reduceIte, mul_zero, add_zero]
    rw [pow_succ', mul_assoc, hidx]

/-- Reverse weighted companion equivalence: for `r ≠ 0`, any solution `Z` of
`D.toWeightedMarkovSDE r` driven by `stackedNoise p ε` recovers the original `(p + 1)`-lag
`FinSDE` recurrence for all times `t ≥ 1`. -/
theorem FinSDE.isSolution_of_toWeightedMarkovSDE {ι Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (D : FinSDE ι (p + 1)) {r : ℝ} (hr : r ≠ 0) {P : Measure Ω}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1) × ι)} {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    (hsol : (D.toWeightedMarkovSDE r).IsSolution P Z (fun t : ℕ ↦ FinSDE.stackedNoise p ε t)) :
    let X : ℤ → Ω → EuclideanSpace ℝ ι := fun t ω ↦
      if _h0 : 0 ≤ t then WithLp.toLp 2 fun i ↦ Z t.toNat ω (0, i)
      else if _hp : -(p : ℤ) ≤ t then
        WithLp.toLp 2 fun i ↦ (r ^ (-t).toNat)⁻¹ * Z 0 ω (⟨(-t).toNat, by omega⟩, i)
      else 0
    ∀ t : ℕ, ∀ᵐ ω ∂P,
      X ((t : ℤ) + 1) ω =
        D.drift (fun k : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)) ω) +
          D.diffusion (fun k : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)) ω) ⊙
            ε ((t : ℤ) + 1) ω := by
  intro X
  have hshift : ∀ t : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin (p + 1),
      X ((t : ℤ) - (k : ℕ)) ω = WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * Z t ω (k, i) := by
    intro t; induction t with
    | zero =>
      refine ae_of_all P fun ω ⟨k, hk⟩ ↦ ?_
      cases k with
      | zero => ext i; simp [X]
      | succ s =>
        have hn0 : ¬ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) - ((⟨s + 1, hk⟩ : Fin (p + 1)) : ℕ) := by
          simp; omega
        have hge : -(p : ℤ) ≤ ((0 : ℕ) : ℤ) - ((⟨s + 1, hk⟩ : Fin (p + 1)) : ℕ) := by
          simp; omega
        have hnat : (-(((0 : ℕ) : ℤ) - ((⟨s + 1, hk⟩ : Fin (p + 1)) : ℕ))).toNat = s + 1 := by
          simp
        ext i
        dsimp only [X]
        rw [dite_eq_right hn0, dite_eq_left hge]
        simp only [hnat]
    | succ t ih =>
      filter_upwards [ih, hsol t] with ω hih hstep ⟨k, hk⟩
      cases k with
      | zero =>
        have hge : (0 : ℤ) ≤ ((t + 1 : ℕ) : ℤ) - ((⟨0, hk⟩ : Fin (p + 1)) : ℕ) := by
          simp; omega
        have hto : (((t + 1 : ℕ) : ℤ) - ((⟨0, hk⟩ : Fin (p + 1)) : ℕ)).toNat = t + 1 := by
          simp
        ext i
        dsimp only [X]
        rw [dite_eq_left hge, hto]
        simp
      | succ s =>
        have heq_t : ((t + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = (t : ℤ) - (s : ℕ) := by omega
        have h0 : (⟨s + 1, hk⟩ : Fin (p + 1)) ≠ 0 := fun h ↦
          Nat.succ_ne_zero s (congrArg Fin.val h)
        have hstep_i (i : ι) := congrArg
          (fun v : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ v (⟨s + 1, hk⟩, i)) hstep
        have hx_i (i : ι) := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hih ⟨s, by omega⟩)
        ext i
        have hi_s := hstep_i i
        simp only [PiLp.add_apply, hadamard_apply, FinSDE.toWeightedMarkovSDE_drift_apply,
          FinSDE.toWeightedMarkovSDE_diffusion_apply, FinSDE.stackedNoise_apply, h0, ↓reduceIte,
          ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          mul_zero, add_zero] at hi_s
        change (X (((t + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) ω) i =
          (r ^ (s + 1))⁻¹ * (Z (t + 1) ω) (⟨s + 1, hk⟩, i)
        rw [heq_t, hi_s, pow_succ', mul_inv_rev, mul_assoc]
        rw [← mul_assoc r⁻¹ r, inv_mul_cancel₀ hr, one_mul]
        simpa [WithLp.ofLp_toLp] using hx_i i
  intro t
  filter_upwards [hshift t, hsol t] with ω hω hstep
  have hhist : (fun k : Fin (p + 1) ↦ X (((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ)) ω) =
      fun k : Fin (p + 1) ↦ WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * Z t ω (k, i) := by
    ext k i
    have hk_eq : ((t : ℤ) + 1) - ((k : ℕ) + 1 : ℤ) = (t : ℤ) - (k : ℕ) := by omega
    rw [hk_eq, hω k]
  ext i
  have hge : (0 : ℤ) ≤ (t : ℤ) + 1 := by omega
  have htoNat : ((t : ℤ) + 1).toNat = t + 1 := by omega
  have hstep_i := congrArg (fun v : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ v (0, i)) hstep
  simp only [PiLp.add_apply, hadamard_apply, FinSDE.toWeightedMarkovSDE_drift_apply,
    FinSDE.toWeightedMarkovSDE_diffusion_apply, FinSDE.stackedNoise_apply, ↓reduceDIte,
    ↓reduceIte, Fin.val_zero, Nat.cast_add, Nat.cast_one] at hstep_i
  simp only [X, hge, ↓reduceDIte, htoNat, WithLp.ofLp_toLp, hhist, PiLp.add_apply, hadamard_apply]
  exact hstep_i

theorem FinSDE.isClosed_stackedWeightedClosedSet {ι : Type*} {p : ℕ} {r : ℝ}
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) :
    IsClosed (FinSDE.stackedWeightedClosedSet p r Xset) := by
  have hcont (k : Fin (p + 1)) : Continuous
      fun z : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦
        (WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (k, i)).continuous)
  have heq : FinSDE.stackedWeightedClosedSet p r Xset =
      ⋂ k : Fin (p + 1),
        (fun z ↦ WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)) ⁻¹' Xset := by
    ext z; simp [FinSDE.stackedWeightedClosedSet_mem]
  rw [heq]
  exact isClosed_iInter fun k ↦ hX.preimage (hcont k)

/-- Weighted companion `toWeightedMarkovSDE r` preserves `ContinuousOn` of `drift` and
`diffusion`. -/
theorem FinSDE.continuousOn_toWeightedMarkovSDE {ι : Type*} {p : ℕ} (D : FinSDE ι (p + 1))
    (r : ℝ) {Xset : Set (EuclideanSpace ℝ ι)}
    (hdrift : ContinuousOn D.drift (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset))
    (hdiff : ContinuousOn D.diffusion (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset)) :
    ContinuousOn (D.toWeightedMarkovSDE r).drift (FinSDE.stackedWeightedClosedSet p r Xset) ∧
      ContinuousOn (D.toWeightedMarkovSDE r).diffusion
        (FinSDE.stackedWeightedClosedSet p r Xset) := by
  let unpack : EuclideanSpace ℝ (Fin (p + 1) × ι) → Fin (p + 1) → EuclideanSpace ℝ ι :=
    fun z k ↦ WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)
  have hunpack_cont : Continuous unpack :=
    continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (k, i)).continuous)
  have hunpack_maps : Set.MapsTo unpack (FinSDE.stackedWeightedClosedSet p r Xset)
      (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset) := fun z hz k _ ↦ hz k
  constructor
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro ⟨⟨k, hk⟩, i⟩
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hdrift.comp hunpack_cont.continuousOn hunpack_maps)
    · simp only [h0, ↓reduceDIte]
      exact (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) ((⟨k - 1, by omega⟩ : Fin (p + 1)), i)).continuous)
        |>.continuousOn
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro ⟨⟨k, hk⟩, i⟩
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hdiff.comp hunpack_cont.continuousOn hunpack_maps)
    · simp only [h0, ↓reduceDIte]
      exact continuous_const.continuousOn

end FinSDEToMarkovSDE

/-! ### 2. General `FinSDE` Interventions (`eq:sde_intervention`) -/

section FinSDEInterventions

private lemma toEuclideanLin_mul_apply' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma diagScale_toEuclideanLin_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (x : EuclideanSpace ℝ ι) :
    I.diagScale.toEuclideanLin x = x + I.force ⊙ x := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ForcingIntervention.diagScale_apply,
    ite_mul, zero_mul, PiLp.add_apply, hadamard_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [add_mul]

/-- Intervention on a finite-lag `FinSDE ι p` starting at `startTime`, modifying `drift` and
`diffusion` to `intervened` for `t ≥ startTime` (`03-model.tex`, Eq. `(eq:sde_intervention)`).
-/
@[ext]
structure FinSDEIntervention (ι : Type*) (p : ℕ) where
  /-- Onset time `t_I` at which the modified dynamics replace the baseline SDE. -/
  startTime : ℤ
  /-- Intervened finite-lag SDE dynamics active for `t ≥ startTime`. -/
  intervened : FinSDE ι p

/-- Causal parent-subset validity (`03-model.tex`, line 19): an intervention `I` on `D` does not
create causal dependencies outside `D.causalGraph` (`\tilde{PA}_{<t}^{(i)} ⊆ PA_{<t}^{(i)}`). -/
def FinSDEIntervention.Valid {ι : Type*} {p : ℕ} (D : FinSDE ι p)
    (I : FinSDEIntervention ι p) : Prop :=
  I.intervened.causalGraph ≤ D.causalGraph

/-- Sample-path solution of a finite-lag SDE `D` under a time-indexed intervention `I`. -/
def FinSDEIntervention.IsSolution {ι Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (I : FinSDEIntervention ι p) (D : FinSDE ι p) (P : Measure Ω)
    (X ε : ℤ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P,
    let S := if I.startTime ≤ t then I.intervened else D
    X t ω = S.drift (fun k : Fin p ↦ X (t - ((k : ℕ) + 1 : ℤ)) ω) +
      S.diffusion (fun k : Fin p ↦ X (t - ((k : ℕ) + 1 : ℤ)) ω) ⊙ ε t ω

/-- View a `VAR(p)` additive intervention as a `FinSDEIntervention`. -/
def AdditiveIntervention.toFinSDEIntervention {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (I : AdditiveIntervention ι) (V : VectorAR ι p) : FinSDEIntervention ι p where
  startTime := I.startTime
  intervened := ({ V with intercept := V.intercept + I.force } : VectorAR ι p).toFinSDE

/-- An additive intervention preserves the `FinSDE` causal graph and is therefore valid. -/
theorem AdditiveIntervention.toFinSDEIntervention_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p) :
    (I.toFinSDEIntervention V).Valid V.toFinSDE := by
  intro i j hij
  change ({ V with intercept := V.intercept + I.force } : VectorAR ι p).toFinSDE.causalGraph.Adj
    i j at hij
  rw [VectorAR.toFinSDE_causalGraph_eq] at hij
  rw [VectorAR.toFinSDE_causalGraph_eq]
  exact hij

/-- Solution equivalence between `AdditiveIntervention.IsIntervenedSolution` and
`FinSDEIntervention.IsSolution`. -/
theorem AdditiveIntervention.isIntervenedSolution_iff_finSDE {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {p : ℕ} (I : AdditiveIntervention ι) (V : VectorAR ι p)
    {P : Measure Ω} {X u : ℤ → Ω → EuclideanSpace ℝ ι} :
    I.IsIntervenedSolution V P X u ↔
      (I.toFinSDEIntervention V).IsSolution V.toFinSDE P X u := by
  refine forall_congr' fun t ↦ eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  by_cases ht : I.startTime ≤ t
  · simp only [AdditiveIntervention.toFinSDEIntervention, ht, ↓reduceIte,
      VectorAR.toFinSDE_drift, VectorAR.toFinSDE_diffusion, hadamard_onesVec_left]
    constructor <;> intro h <;> rw [h] <;> abel
  · simp only [AdditiveIntervention.toFinSDEIntervention, ht, ↓reduceIte,
      VectorAR.toFinSDE_drift, VectorAR.toFinSDE_diffusion, hadamard_onesVec_left, add_zero]

/-- Post-forcing `FinSDE` dynamics obtained by absorbing `(1 + F_diag)⁻¹` into both the drift and
the Hadamard diffusion coefficient (`03-model.tex`, Eq. `(13)`; `04-interventions.tex`,
Eq. `(eq:do-like)`). -/
def ForcingIntervention.toFinSDE {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (I : ForcingIntervention ι) (V : VectorAR ι p) : FinSDE ι p where
  drift hist := (I.toIntervenedVAR V).intercept +
    ∑ k : Fin p, ((I.toIntervenedVAR V).lag k).toEuclideanLin (hist k)
  diffusion _ := WithLp.toLp 2 fun i ↦ (1 + I.force i)⁻¹

/-- View a `VAR(p)` forcing intervention as a `FinSDEIntervention`. -/
def ForcingIntervention.toFinSDEIntervention {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (I : ForcingIntervention ι) (V : VectorAR ι p) : FinSDEIntervention ι p where
  startTime := I.startTime
  intervened := I.toFinSDE V

/-- `I.toFinSDE V` has the exact same causal dependency graph as `V` (since `1 + F_i > 0`). -/
theorem ForcingIntervention.toFinSDE_causalGraph_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p) :
    (I.toFinSDE V).causalGraph = V.causalGraph := by
  have h1 : (I.toFinSDE V).causalGraph = (I.toIntervenedVAR V).toFinSDE.causalGraph := by
    ext i j
    simp [FinSDE.causalGraph_adj, ForcingIntervention.toFinSDE, VectorAR.toFinSDE_drift,
      VectorAR.toFinSDE_diffusion]
  rw [h1, VectorAR.toFinSDE_causalGraph_eq]
  ext i j
  simp only [VectorAR.causalGraph_adj, ForcingIntervention.toIntervenedVAR_lag,
    ForcingIntervention.diagScale_inv_eq, Matrix.diagonal_mul]
  refine exists_congr fun k ↦ ?_
  exact mul_ne_zero_iff_left (inv_ne_zero (by linarith [I.force_nonneg j]))

/-- A forcing intervention on a `VAR(p)` preserves causal parents and is therefore valid in the
sense of `eq:sde_intervention`. -/
theorem ForcingIntervention.toFinSDEIntervention_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p) :
    (I.toFinSDEIntervention V).Valid V.toFinSDE := by
  intro i j hij
  change (I.toFinSDE V).causalGraph.Adj i j at hij
  rw [I.toFinSDE_causalGraph_eq V] at hij
  rw [VectorAR.toFinSDE_causalGraph_eq]
  exact hij

/-- Exact equivalence between `ForcingIntervention.IsIntervenedSolution` and
`FinSDEIntervention.IsSolution` under the same innovation process `u`. -/
theorem ForcingIntervention.isIntervenedSolution_iff_finSDE {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    {P : Measure Ω} {X u : ℤ → Ω → EuclideanSpace ℝ ι} :
    I.IsIntervenedSolution V P X u ↔
      (I.toFinSDEIntervention V).IsSolution V.toFinSDE P X u := by
  have hL : I.diagScale⁻¹ * I.diagScale = 1 :=
    Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
  have hR : I.diagScale * I.diagScale⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ I.isUnit_det_diagScale
  refine forall_congr' fun t ↦ eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  by_cases ht : I.startTime ≤ t
  · simp only [ForcingIntervention.toFinSDEIntervention, ht, ↓reduceIte,
      ForcingIntervention.toFinSDE, hadamard_sub_right]
    have hdiff_eq : (WithLp.toLp 2 fun i ↦ (1 + I.force i)⁻¹) ⊙ u t ω =
        I.diagScale⁻¹.toEuclideanLin (u t ω) := by
      ext i
      simp only [hadamard_apply, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
        I.diagScale_inv_eq, Matrix.mulVec_diagonal]
    rw [hdiff_eq]
    constructor
    · intro h
      have hdiag : I.diagScale.toEuclideanLin (X t ω) =
          V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
            I.force ⊙ I.target + u t ω := by
        rw [diagScale_toEuclideanLin_comp]; nth_rw 1 [h]; abel
      calc X t ω = (I.diagScale⁻¹ * I.diagScale).toEuclideanLin (X t ω) := by
            rw [hL, toEuclideanLin_one_apply']
        _ = I.diagScale⁻¹.toEuclideanLin (I.diagScale.toEuclideanLin (X t ω)) :=
            toEuclideanLin_mul_apply' _ _ _
        _ = (I.toIntervenedVAR V).intercept + ∑ k : Fin p,
              ((I.toIntervenedVAR V).lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
              I.diagScale⁻¹.toEuclideanLin (u t ω) := by
            rw [hdiag, map_add, map_add, map_add, map_sum]
            have hint : I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) =
                (I.toIntervenedVAR V).intercept := rfl
            have hlag (k : Fin p) :
                I.diagScale⁻¹.toEuclideanLin
                    ((V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω)) =
                  ((I.toIntervenedVAR V).lag k).toEuclideanLin
                    (X (t - ((k : ℕ) + 1 : ℤ)) ω) :=
              (toEuclideanLin_mul_apply' _ _ _).symm
            simp_rw [hlag, ← hint, map_add]; abel
    · intro h
      have hm := congrArg I.diagScale.toEuclideanLin h
      simp only [ForcingIntervention.toIntervenedVAR_intercept,
        ForcingIntervention.toIntervenedVAR_lag, map_add, map_sum,
        ← toEuclideanLin_mul_apply', ← Matrix.mul_assoc, hR, Matrix.one_mul,
        toEuclideanLin_one_apply'] at hm
      rw [diagScale_toEuclideanLin_comp] at hm
      calc X t ω = (X t ω + I.force ⊙ X t ω) - I.force ⊙ X t ω := by abel
        _ = _ := by rw [hm]; abel
  · simp only [ForcingIntervention.toFinSDEIntervention, ht, ↓reduceIte,
      VectorAR.toFinSDE_drift, VectorAR.toFinSDE_diffusion, hadamard_onesVec_left, add_zero]

end FinSDEInterventions

end Papers.arxiv_2410_10502
