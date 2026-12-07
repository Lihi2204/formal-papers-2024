module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Strict Discrete-Time Cyclostationarity and Inhomogeneous Markov Path Laws

Self-contained definitions and properties of strict discrete-time cyclostationarity
`IsCyclostationary` and Ionescu–Tulcea trajectory laws `inhomogMarkovLaw` for
time-inhomogeneous Markov kernels used by `Papers.arxiv_2409_10455`.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2409_10455

/-! ### 1. Strict Discrete-Time Cyclostationarity -/

/-- A discrete-time stochastic process `X : ℕ → Ω → α` on `(Ω, P)` is strictly `T`-cyclostationary
if all finite-dimensional joint distributions are invariant under shifting time indices by `T`. -/
def IsCyclostationary {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (P : Measure Ω) (T : ℕ) : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℕ),
    IdentDistrib (fun ω (i : Fin m) ↦ X (t i + T) ω) (fun ω (i : Fin m) ↦ X (t i) ω) P P

theorem IsCyclostationary.identDistrib_single {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) :
    IdentDistrib (X (t + T)) (X t) P P := by
  have h1 := hX 1 (fun _ ↦ t)
  exact h1.comp (measurable_pi_apply (0 : Fin 1))

theorem IsCyclostationary.measure_preimage_eq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) {s : Set α} (hs : MeasurableSet s) :
    P (X (t + T) ⁻¹' s) = P (X t ⁻¹' s) :=
  (hX.identDistrib_single t).measure_mem_eq hs

theorem IsCyclostationary.mul_right {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T) (m : ℕ) :
    IsCyclostationary X P (T * m) := by
  induction m with
  | zero =>
    intro k t
    simpa only [mul_zero, add_zero] using IdentDistrib.refl (hX k t).aemeasurable_snd
  | succ m ih =>
    intro k t
    have hshift : (fun ω (i : Fin k) ↦ X (t i + T * (m + 1)) ω) =
        (fun ω (i : Fin k) ↦ X ((t i + T * m) + T) ω) := by
      funext ω i; congr 1; rw [mul_add, mul_one, add_assoc]
    rw [hshift]
    exact (hX k (fun i ↦ t i + T * m)).trans (ih k t)

theorem IsCyclostationary.identDistrib_mod {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T) (t : ℕ) :
    IdentDistrib (X t) (X (t % T)) P P := by
  have h := (hX.mul_right (t / T)).identDistrib_single (t % T)
  rwa [Nat.mod_add_div] at h

theorem IsCyclostationary.comp_periodic {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) {f : ℕ → α → β} (hf : ∀ t, Measurable (f t))
    (hper : ∀ t x, f (t + T) x = f t x) :
    IsCyclostationary (fun t ω ↦ f t (X t ω)) P T := by
  intro m t
  let F : (Fin m → α) → (Fin m → β) := fun v i ↦ f (t i) (v i)
  have hF : Measurable F :=
    measurable_pi_iff.2 fun i ↦ (hf (t i)).comp (measurable_pi_apply i)
  have hcomp := (hX m t).comp hF
  have hlhs : F ∘ (fun ω (i : Fin m) ↦ X (t i + T) ω) =
      (fun ω (i : Fin m) ↦ f (t i + T) (X (t i + T) ω)) := by
    funext ω i
    exact (hper (t i) (X (t i + T) ω)).symm
  have hrhs : F ∘ (fun ω (i : Fin m) ↦ X (t i) ω) =
      (fun ω (i : Fin m) ↦ f (t i) (X (t i) ω)) := rfl
  rwa [hlhs, hrhs] at hcomp

theorem IsCyclostationary.map_coord {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (ℕ → α)} {T : ℕ} {f : α → β} (hf : Measurable f)
    (h : IsCyclostationary (fun t ω ↦ f (ω t)) μ T) :
    IsCyclostationary (fun t ω ↦ ω t) (μ.map fun ω t ↦ f (ω t)) T := by
  intro m t
  have hproj : Measurable (fun (ω : ℕ → α) t ↦ f (ω t)) :=
    measurable_pi_iff.2 fun n ↦ hf.comp (measurable_pi_apply n)
  have h1 : Measurable (fun (ω : ℕ → β) (i : Fin m) ↦ ω (t i + T)) := by fun_prop
  have h2 : Measurable (fun (ω : ℕ → β) (i : Fin m) ↦ ω (t i)) := by fun_prop
  refine ⟨h1.aemeasurable, h2.aemeasurable, ?_⟩
  rw [Measure.map_map h1 hproj, Measure.map_map h2 hproj]
  exact (h m t).map_eq

/-! ### 2. Time-Inhomogeneous Markov Path Laws via Ionescu–Tulcea -/

private def iicEquivFin (S : Type*) [MeasurableSpace S] (n : ℕ) :
    ((_ : ↥(Iic n)) → S) ≃ᵐ (Fin (n + 1) → S) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ↥(Iic n) ↦ S)
    ((Iic n).orderIsoOfFin (k := n + 1) (by simp))).symm

private theorem coe_orderIsoIic_apply (n : ℕ) (i : Fin (n + 1)) :
    (((Iic n).orderIsoOfFin (k := n + 1) (by simp) i : ↥(Iic n)) : ℕ) = i := by
  rw [Finset.coe_orderIsoOfFin_apply]
  symm
  exact congrFun (Finset.orderEmbOfFin_unique (by simp)
    (fun j ↦ mem_Iic.2 (Nat.le_of_lt_succ j.2)) Fin.val_strictMono) i

@[simp]
private theorem iicEquivFin_apply {S : Type*} [MeasurableSpace S] (n : ℕ)
    (u : (_ : ↥(Iic n)) → S) (i : Fin (n + 1)) :
    iicEquivFin S n u i = u ⟨i.1, mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩ := by
  change u ((Iic n).orderIsoOfFin (k := n + 1) (by simp) i) = _
  congr 1
  ext
  exact coe_orderIsoIic_apply n i

private def inhomogStep {S : Type*} [MeasurableSpace S] (κ : ℕ → Kernel S S) (n : ℕ) :
    Kernel ((_ : ↥(Iic n)) → S) S :=
  (κ n).comap (fun u ↦ u ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

private instance {S : Type*} [MeasurableSpace S] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) : IsMarkovKernel (inhomogStep κ n) :=
  inferInstanceAs (IsMarkovKernel ((κ n).comap _ _))

/-- Time-`n` one-dimensional marginal law of the inhomogeneous Markov chain with initial measure
`μ` and step kernels `κ`. -/
@[expose] def inhomogMarginal {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (κ : ℕ → Kernel S S) : ℕ → Measure S
  | 0 => μ
  | n + 1 => (inhomogMarginal μ κ n).bind (κ n)

@[simp]
theorem inhomogMarginal_zero {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (κ : ℕ → Kernel S S) :
    inhomogMarginal μ κ 0 = μ := by rfl

theorem inhomogMarginal_succ {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (κ : ℕ → Kernel S S) (n : ℕ) :
    inhomogMarginal μ κ (n + 1) = (inhomogMarginal μ κ n).bind (κ n) := by rfl

/-- Canonical Ionescu–Tulcea path measure on `ℕ → S` for an inhomogeneous Markov chain with
initial law `μ` and step kernels `κ : ℕ → Kernel S S`. -/
def inhomogMarkovLaw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ ↦ S) μ (inhomogStep κ)

instance isProbabilityMeasure_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] :
    IsProbabilityMeasure (inhomogMarkovLaw μ κ) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

instance isFiniteMeasure_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] :
    IsFiniteMeasure (inhomogMarkovLaw μ κ) :=
  inferInstanceAs (IsFiniteMeasure (Kernel.trajMeasure _ _))

instance sFinite_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] :
    SFinite (inhomogMarkovLaw μ κ) :=
  inferInstanceAs (SFinite (Kernel.trajMeasure _ _))

private def inhomogMarkovKernel {S : Type*} [MeasurableSpace S] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] : Kernel S (ℕ → S) :=
  (Kernel.traj (inhomogStep κ) 0).comap
    (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ S).symm
    (MeasurableEquiv.measurable _)

private instance {S : Type*} [MeasurableSpace S] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] : IsMarkovKernel (inhomogMarkovKernel κ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))

private theorem inhomogMarkovLaw_eq_comp {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    inhomogMarkovLaw μ κ = inhomogMarkovKernel κ ∘ₘ μ := by
  rw [inhomogMarkovLaw, Kernel.trajMeasure,
    Measure.bind_map (MeasurableEquiv.measurable _).aemeasurable (Kernel.aemeasurable _),
    inhomogMarkovKernel, Kernel.coe_comap, Function.comp_def]

private theorem inhomogMarkovKernel_apply {S : Type*} [MeasurableSpace S]
    (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] (x : S) :
    inhomogMarkovKernel κ x = inhomogMarkovLaw (Measure.dirac x) κ := by
  rw [inhomogMarkovLaw_eq_comp, Measure.dirac_bind (Kernel.measurable _)]

private theorem map_frestrictLe_zero_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    (inhomogMarkovLaw μ κ).map (frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ S).symm := by
  rw [inhomogMarkovLaw, Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]

private theorem map_eval_zero_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    (inhomogMarkovLaw μ κ).map (fun x ↦ x 0) = μ := by
  have hcomp : (fun x : ℕ → S ↦ x 0) =
      (fun u : ((_ : ↥(Iic (0 : ℕ))) → S) ↦ u ⟨0, mem_Iic.2 le_rfl⟩) ∘ frestrictLe 0 := rfl
  have hid : (fun u : ((_ : ↥(Iic (0 : ℕ))) → S) ↦ u ⟨0, mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ S).symm = id := by
    funext a
    simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc (inhomogMarkovLaw μ κ).map (fun x ↦ x 0)
      = ((inhomogMarkovLaw μ κ).map (frestrictLe 0)).map
          (fun u : ((_ : ↥(Iic (0 : ℕ))) → S) ↦ u ⟨0, mem_Iic.2 le_rfl⟩) := by
        rw [Measure.map_map (μ := inhomogMarkovLaw μ κ) (f := frestrictLe 0)
          (g := fun u : ((_ : ↥(Iic (0 : ℕ))) → S) ↦ u ⟨0, mem_Iic.2 le_rfl⟩)
          (by fun_prop) (measurable_frestrictLe 0), hcomp]
    _ = μ := by
        rw [map_frestrictLe_zero_inhomogMarkovLaw,
          Measure.map_map (μ := μ)
            (f := ⇑(MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ S).symm)
            (g := fun u : ((_ : ↥(Iic (0 : ℕ))) → S) ↦ u ⟨0, mem_Iic.2 le_rfl⟩)
            (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

/-- One-step prefix-extension Markov property for `inhomogMarkovLaw`. -/
theorem map_prefix_succ_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ κ).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
      ((inhomogMarkovLaw μ κ).map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
        (κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  have he : Measurable (iicEquivFin S n) := (iicEquivFin S n).measurable
  have hmap : Measurable (Prod.map (iicEquivFin S n) (id : S → S)) := he.prodMap measurable_id
  have hstep : inhomogStep κ n =
      ((κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).comap (iicEquivFin S n) he := by
    ext u s _
    simp [inhomogStep, Kernel.comap_apply, iicEquivFin_apply]
  calc (inhomogMarkovLaw μ κ).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1)))
      = ((inhomogMarkovLaw μ κ).map (fun x ↦ (frestrictLe n x, x (n + 1)))).map
          (Prod.map (iicEquivFin S n) id) := by
        rw [Measure.map_map hmap (by fun_prop)]
        congr 1
        funext x
        apply Prod.ext
        · funext i; simp [frestrictLe, iicEquivFin_apply]
        · rfl
    _ = (((inhomogMarkovLaw μ κ).map (frestrictLe n)) ⊗ₘ inhomogStep κ n).map
          (Prod.map (iicEquivFin S n) id) := by
        rw [inhomogMarkovLaw,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((inhomogMarkovLaw μ κ).map (frestrictLe n)).map (iicEquivFin S n) ⊗ₘ
          (κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
        rw [hstep]; exact Measure.map_prodMap_compProd_comap _ _ he
    _ = _ := by
        rw [Measure.map_map he (measurable_frestrictLe n)]
        congr 2
        funext x i
        exact iicEquivFin_apply n (frestrictLe n x) i

private theorem map_pair_succ_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ κ).map (fun x ↦ (x n, x (n + 1))) =
      ((inhomogMarkovLaw μ κ).map fun x ↦ x n) ⊗ₘ (κ n) := by
  have hlast : Measurable fun w : Fin (n + 1) → S ↦ w (Fin.last n) :=
    measurable_pi_apply (Fin.last n)
  have hmap : Measurable
      (Prod.map (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) (id : S → S)) :=
    hlast.prodMap measurable_id
  have hprod : Measurable
      fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1)) := by fun_prop
  calc (inhomogMarkovLaw μ κ).map (fun x ↦ (x n, x (n + 1)))
      = ((inhomogMarkovLaw μ κ).map
          fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))).map
          (Prod.map (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) id) := by
        rw [Measure.map_map hmap hprod]; rfl
    _ = (((inhomogMarkovLaw μ κ).map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
          (κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) hlast).map
          (Prod.map (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) id) := by
        rw [map_prefix_succ_inhomogMarkovLaw]
    _ = ((inhomogMarkovLaw μ κ).map fun x (i : Fin (n + 1)) ↦ x i.1).map
          (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) ⊗ₘ (κ n) :=
        Measure.map_prodMap_compProd_comap _ _ hlast
    _ = _ := by rw [Measure.map_map hlast (by fun_prop)]; rfl

private theorem map_eval_succ_inhomogMarkovLaw_of_sFinite {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ κ).map (fun x ↦ x (n + 1)) =
      ((inhomogMarkovLaw μ κ).map fun x ↦ x n).bind (κ n) := by
  rw [← Measure.snd_compProd, ← map_pair_succ_inhomogMarkovLaw, Measure.snd_map_prodMk₀]
  exacts [(measurable_pi_apply n).aemeasurable, (measurable_pi_apply (n + 1)).aemeasurable]

private def inhomogStepKernelProd {S : Type*} [MeasurableSpace S]
    (κ : ℕ → Kernel S S) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => (κ n) ∘ₖ inhomogStepKernelProd κ n

private theorem inhomogMarginal_eq_comp {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (κ : ℕ → Kernel S S) (n : ℕ) :
    inhomogMarginal μ κ n = inhomogStepKernelProd κ n ∘ₘ μ := by
  induction n with
  | zero => simp [inhomogMarginal, inhomogStepKernelProd]
  | succ n ih =>
    rw [inhomogMarginal_succ, ih, inhomogStepKernelProd, Measure.comp_assoc]

private theorem inhomogMarkovKernel_map_eval {S : Type*} [MeasurableSpace S]
    (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovKernel κ).map (fun w ↦ w n) = inhomogStepKernelProd κ n := by
  ext1 x
  rw [Kernel.map_apply _ (measurable_pi_apply n), inhomogMarkovKernel_apply]
  induction n with
  | zero =>
    rw [map_eval_zero_inhomogMarkovLaw, inhomogStepKernelProd]
    exact (Kernel.id_apply x).symm
  | succ n ih =>
    rw [map_eval_succ_inhomogMarkovLaw_of_sFinite, ih, inhomogStepKernelProd, Kernel.comp_apply]

/-- The time-`n` marginal of `inhomogMarkovLaw μ κ` is `inhomogMarginal μ κ n`. -/
@[simp]
theorem map_eval_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ κ).map (fun w ↦ w n) = inhomogMarginal μ κ n := by
  rw [inhomogMarkovLaw_eq_comp, Measure.map_comp _ _ (measurable_pi_apply n),
    inhomogMarkovKernel_map_eval, inhomogMarginal_eq_comp]

private theorem map_comp_eq_of_map_eq {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {μ μ' : Measure β} {g : γ → δ} {h : β → γ} (hg : Measurable g)
    (hh : Measurable h) (heq : μ.map h = μ'.map h) : μ.map (g ∘ h) = μ'.map (g ∘ h) := by
  rw [← Measure.map_map hg hh, ← Measure.map_map hg hh, heq]

private theorem eq_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    {ν : Measure (ℕ → S)}
    (h₀ : ν.map (fun x ↦ x 0) = μ)
    (hstep : ∀ n, ν.map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
      (ν.map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
        (κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    ν = inhomogMarkovLaw μ κ := by
  have hpre : ∀ n : ℕ, ν.map (fun x (i : Fin (n + 1)) ↦ x i.1) =
      (inhomogMarkovLaw μ κ).map (fun x (i : Fin (n + 1)) ↦ x i.1) := by
    intro n
    induction n with
    | zero =>
      have hc : (fun (x : ℕ → S) (i : Fin 1) ↦ x i.1) =
          (fun (a : S) (_ : Fin 1) ↦ a) ∘ (fun x : ℕ → S ↦ x 0) := by
        funext x i; simp [Fin.fin_one_eq_zero i]
      rw [hc]
      exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop)
        (h₀.trans (map_eval_zero_inhomogMarkovLaw μ κ).symm)
    | succ n ih =>
      have hc : (fun (x : ℕ → S) (i : Fin (n + 2)) ↦ x i.1) =
          (fun p : (Fin (n + 1) → S) × S ↦ Fin.snoc p.1 p.2) ∘
            (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) := by
        funext x i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hsnoc : Measurable
          fun p : (Fin (n + 1) → S) × S ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → S) :=
        measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
      rw [hc]
      refine map_comp_eq_of_map_eq hsnoc (by fun_prop) ?_
      rw [hstep, ih, map_prefix_succ_inhomogMarkovLaw]
  refine (measure_eq_of_prefixProj_map_eq fun n ↦ ?_).symm
  have hc : prefixProj S n = (fun (w : Fin (n + 1) → S) (i : Fin n) ↦ w i.castSucc) ∘
      (fun x (i : Fin (n + 1)) ↦ x i.1) := by
    funext x i; simp
  rw [hc]
  exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop) (hpre n).symm

/-- A `T`-periodic inhomogeneous Markov chain whose marginal returns to `μ` at time `T` defines a
strictly `T`-cyclostationary coordinate process under `inhomogMarkovLaw μ κ`. -/
theorem isCyclostationary_inhomogMarkovLaw {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)] {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) (hmarg : inhomogMarginal μ κ T = μ) :
    IsCyclostationary (fun t (ω : ℕ → S) ↦ ω t) (inhomogMarkovLaw μ κ) T := by
  let shift : (ℕ → S) → (ℕ → S) := fun ω n ↦ ω (n + T)
  have hshift_meas : Measurable shift :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + T)
  have hshift_eq : (inhomogMarkovLaw μ κ).map shift = inhomogMarkovLaw μ κ := by
    refine eq_inhomogMarkovLaw ?_ fun n ↦ ?_
    · rw [Measure.map_map (measurable_pi_apply 0) hshift_meas]
      have h0 : (fun x : ℕ → S ↦ x 0) ∘ shift = fun ω : ℕ → S ↦ ω T := by
        funext ω; simp [shift]
      rw [h0, map_eval_inhomogMarkovLaw, hmarg]
    · let drop : (Fin (T + n + 1) → S) → (Fin (n + 1) → S) :=
        fun v i ↦ v ⟨i.1 + T, by omega⟩
      have hdrop_meas : Measurable drop :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_apply (⟨i.1 + T, by omega⟩ : Fin (T + n + 1))
      have hpair_meas : Measurable
          (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) := by fun_prop
      have hpairBig_meas : Measurable
          (fun x : ℕ → S ↦ ((fun i : Fin (T + n + 1) ↦ x i.1), x (T + n + 1))) := by fun_prop
      have hcomp_eq :
          (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) ∘ shift =
          (Prod.map drop (id : S → S)) ∘
            (fun x : ℕ → S ↦ ((fun i : Fin (T + n + 1) ↦ x i.1), x (T + n + 1))) := by
        funext x
        apply Prod.ext
        · funext i; rfl
        · dsimp only [Function.comp_apply, shift, Prod.map_apply, id_eq]
          congr 1; omega
      have hpre_eq : (fun (x : ℕ → S) (i : Fin (n + 1)) ↦ x i.1) ∘ shift =
          drop ∘ (fun (x : ℕ → S) (i : Fin (T + n + 1)) ↦ x i.1) := by
        funext x i; rfl
      have hcomap_eq :
          (κ (T + n)).comap (fun w : Fin (T + n + 1) → S ↦ w (Fin.last (T + n)))
            (measurable_pi_apply (Fin.last (T + n))) =
          ((κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n))).comap drop hdrop_meas := by
        ext v s _
        have hkn : κ (T + n) = κ n := by rw [add_comm, hκ n]
        have hlast : drop v (Fin.last n) = v (Fin.last (T + n)) := by
          dsimp only [drop]
          congr 1
          ext
          simp only [Fin.val_last]
          omega
        simp [Kernel.comap_apply, hkn, hlast]
      calc ((inhomogMarkovLaw μ κ).map shift).map
              (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1)))
          = (inhomogMarkovLaw μ κ).map
              ((fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) ∘ shift) :=
            Measure.map_map hpair_meas hshift_meas
        _ = ((inhomogMarkovLaw μ κ).map
              (fun x ↦ ((fun i : Fin (T + n + 1) ↦ x i.1), x (T + n + 1)))).map
              (Prod.map drop id) := by
            rw [hcomp_eq, ← Measure.map_map (hdrop_meas.prodMap measurable_id) hpairBig_meas]
        _ = (((inhomogMarkovLaw μ κ).map fun x (i : Fin (T + n + 1)) ↦ x i.1) ⊗ₘ
              (κ (T + n)).comap (fun w : Fin (T + n + 1) → S ↦ w (Fin.last (T + n)))
                (measurable_pi_apply (Fin.last (T + n)))).map
              (Prod.map drop id) := by
            rw [map_prefix_succ_inhomogMarkovLaw]
        _ = ((inhomogMarkovLaw μ κ).map fun x (i : Fin (T + n + 1)) ↦ x i.1).map drop ⊗ₘ
              (κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
                (measurable_pi_apply (Fin.last n)) := by
            rw [hcomap_eq]
            exact Measure.map_prodMap_compProd_comap _ _ hdrop_meas
        _ = (((inhomogMarkovLaw μ κ).map shift).map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
              (κ n).comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
                (measurable_pi_apply (Fin.last n)) := by
            rw [Measure.map_map hdrop_meas (by fun_prop),
              Measure.map_map (by fun_prop) hshift_meas, hpre_eq]
  intro m t
  have hproj_meas : Measurable (fun (ω : ℕ → S) (i : Fin m) ↦ ω (t i)) := by fun_prop
  refine ⟨(hproj_meas.comp hshift_meas).aemeasurable, hproj_meas.aemeasurable, ?_⟩
  change (inhomogMarkovLaw μ κ).map ((fun (ω : ℕ → S) (i : Fin m) ↦ ω (t i)) ∘ shift) =
    (inhomogMarkovLaw μ κ).map (fun (ω : ℕ → S) (i : Fin m) ↦ ω (t i))
  rw [← Measure.map_map hproj_meas hshift_meas, hshift_eq]

end Papers.arxiv_2409_10455
