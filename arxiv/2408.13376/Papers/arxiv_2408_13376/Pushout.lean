module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Bakirtzis, Michail Savvas, Ruihan
   Zhao, Sandeep Chinchali, Ufuk Topcu, "Reduce, Reuse, Recycle: Categories for Compositional
   Reinforcement Learning", arXiv:2408.13376 (v1), https://arxiv.org/abs/2408.13376, DOI:
   https://doi.org/10.3233/faia240797. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.13376/README.md.
-/

public import Papers.arxiv_2408_13376.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Pushouts and Gluing of Markov Decision Processes

Formalizes Theorem 1 (`\label{theorem:pushout}`), Proposition 2 (`\label{prop:gluing}`),
forward-preserving fullness of pushouts, finiteness/measurability helpers, and functorial pushout
comparison for sequential task truncation in `manuscript.tex`
(`arXiv:2408.13376v1`).

## Main declarations

- `Papers.arxiv_2408_13376.pushoutMDP`: explicit pushout $\mathcal{M}_1 \cup_{\mathcal{M}_3}
  \mathcal{M}_2$ in $\mathsf{MDP}$.
- `Papers.arxiv_2408_13376.pushoutMDP.inl`, `Papers.arxiv_2408_13376.pushoutMDP.inr`:
  canonical pushout inclusions.
- `Papers.arxiv_2408_13376.pushoutMDP.isColimit`,
  `Papers.arxiv_2408_13376.pushoutMDP.isPushout`,
  `Papers.arxiv_2408_13376.instHasPushoutsMDP`: universal property of `pushoutMDP` and
  `HasPushouts` instance on `MDP` (Theorem 1).
- `Papers.arxiv_2408_13376.isSubprocessMor_of_isPushout_left`,
  `Papers.arxiv_2408_13376.isSubprocessMor_of_isPushout_right`,
  `Papers.arxiv_2408_13376.isSubprocess_pushout_of_isSubprocess`: gluing of subprocesses along
  common subprocesses (Proposition 2).
- `Papers.arxiv_2408_13376.isFullSubprocessMor_pushoutMDP_inr`,
  `Papers.arxiv_2408_13376.isFullSubprocessMor_of_isPushout_right`: pushouts preserve full
  subprocesses along the opposite inclusion.
- `Papers.arxiv_2408_13376.pushoutMDP_map`,
  `Papers.arxiv_2408_13376.isFullSubprocessMor_pushoutMDP_map`: functorial pushout comparison
  map and fullness preservation.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2408.13376v1`):
- Theorem 1 (`\label{theorem:pushout}`, L293-301): `pushoutMDP`, `pushoutMDP.isPushout`,
  `instHasPushoutsMDP`.
- Proposition 2 (`\label{prop:gluing}`, L308-310): `isSubprocessMor_pushoutMDP_inl`,
  `isSubprocessMor_pushoutMDP_inr`, `isSubprocessMor_of_isPushout_left`,
  `isSubprocessMor_of_isPushout_right`, `isSubprocess_pushout_of_isSubprocess`.
-/

public section

namespace Papers.arxiv_2408_13376

open CategoryTheory MeasureTheory

attribute [local instance] MDP.measS

universe u v

section PushoutConstruction

/-- Explicit pushout $\mathcal{M}_1 \cup_{\mathcal{M}_3} \mathcal{M}_2$ in $\mathsf{MDP}$ of a
span $m_1 \colon \mathcal{M}_3 \to \mathcal{M}_1$, $m_2 \colon \mathcal{M}_3 \to \mathcal{M}_2$.
State and action spaces are type-level pushouts, equipped with the coinduced pushout
$\sigma$-algebra on $S$ and quotient-lifted $\psi$, $T$, and $R$. -/
@[expose] noncomputable def pushoutMDP {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) : MDP.{u, v} :=
  let measS : MeasurableSpace (Limits.Types.Pushout (↾m₁.f) (↾m₂.f)) :=
    M₁.measS.map (fun s ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) s) ⊓
      M₂.measS.map (fun s ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s)
  let _ : MeasurableSpace (Limits.Types.Pushout (↾m₁.f) (↾m₂.f)) := measS
  { S := Limits.Types.Pushout (↾m₁.f) (↾m₂.f)
    measS := measS
    A := Limits.Types.Pushout (↾m₁.g) (↾m₂.g)
    ψ := Quot.lift
      (Sum.elim
        (fun a₁ ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) (M₁.ψ a₁))
        (fun a₂ ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) (M₂.ψ a₂)))
      (fun _ _ h ↦ by
        cases h with | inl_inr a₃ =>
          dsimp only [Sum.elim_inl, Sum.elim_inr]
          change Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) (M₁.ψ (m₁.g a₃)) =
            Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) (M₂.ψ (m₂.g a₃))
          rw [MDP.compat_ψ_apply m₁ a₃, MDP.compat_ψ_apply m₂ a₃]
          exact Quot.sound (Limits.Types.Pushout.Rel.inl_inr (M₃.ψ a₃)))
    T := Quot.lift
      (Sum.elim
        (fun a₁ ↦ (M₁.T a₁).map (fun s ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) s))
        (fun a₂ ↦ (M₂.T a₂).map (fun s ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s)))
      (fun _ _ h ↦ by
        cases h with | inl_inr a₃ =>
          have hinl : Measurable (fun s ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) s) :=
            fun _ hE ↦ hE.1
          have hinr : Measurable (fun s ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s) :=
            fun _ hE ↦ hE.2
          dsimp only [Sum.elim_inl, Sum.elim_inr]
          change (M₁.T (m₁.g a₃)).map (fun s ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) s) =
            (M₂.T (m₂.g a₃)).map (fun s ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s)
          rw [m₁.compat_T a₃, m₂.compat_T a₃,
            probabilityMeasure_map_comp (M₃.T a₃) m₁.measurable_f hinl,
            probabilityMeasure_map_comp (M₃.T a₃) m₂.measurable_f hinr]
          congr 1
          exact funext fun s₃ ↦ Quot.sound (Limits.Types.Pushout.Rel.inl_inr s₃))
    R := Quot.lift (Sum.elim M₁.R M₂.R)
      (fun _ _ h ↦ by
        cases h with | inl_inr a₃ =>
          dsimp only [Sum.elim_inl, Sum.elim_inr]
          change M₁.R (m₁.g a₃) = M₂.R (m₂.g a₃)
          rw [MDP.compat_R_apply m₁ a₃, MDP.compat_R_apply m₂ a₃]) }

/-- State space of `pushoutMDP m₁ m₂` as the type-level pushout of state maps. -/
@[simp] lemma pushoutMDP_S {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    (pushoutMDP m₁ m₂).S = Limits.Types.Pushout (↾m₁.f) (↾m₂.f) := rfl

/-- Measurable structure on `(pushoutMDP m₁ m₂).S`. -/
lemma pushoutMDP_measS {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    (pushoutMDP m₁ m₂).measS =
      M₁.measS.map (fun s ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) s) ⊓
        M₂.measS.map (fun s ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s) := rfl

/-- Action space of `pushoutMDP m₁ m₂` as the type-level pushout of action maps. -/
@[simp] lemma pushoutMDP_A {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    (pushoutMDP m₁ m₂).A = Limits.Types.Pushout (↾m₁.g) (↾m₂.g) := rfl

/-- Left inclusion morphism $\mathcal{M}_1 \to \mathcal{M}_1 \cup_{\mathcal{M}_3} \mathcal{M}_2$
into the pushout MDP. -/
noncomputable def pushoutMDP.inl {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) : M₁ ⟶ pushoutMDP m₁ m₂ where
  f := fun s ↦ Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) s
  g := fun a ↦ Limits.Types.Pushout.inl (↾m₁.g) (↾m₂.g) a
  measurable_f := fun _ hE ↦ hE.1
  compat_ψ := rfl
  compat_T _ := ProbabilityMeasure.toMeasure_injective rfl
  compat_R := rfl

/-- Right inclusion morphism $\mathcal{M}_2 \to \mathcal{M}_1 \cup_{\mathcal{M}_3} \mathcal{M}_2$
into the pushout MDP. -/
noncomputable def pushoutMDP.inr {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) : M₂ ⟶ pushoutMDP m₁ m₂ where
  f := fun s ↦ Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s
  g := fun a ↦ Limits.Types.Pushout.inr (↾m₁.g) (↾m₂.g) a
  measurable_f := fun _ hE ↦ hE.2
  compat_ψ := rfl
  compat_T _ := ProbabilityMeasure.toMeasure_injective rfl
  compat_R := rfl

/-- Pointwise evaluation of `(pushoutMDP.inl m₁ m₂).f` as a quotient class. -/
@[simp] lemma pushoutMDP_inl_f {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂)
    (s : M₁.S) :
    (pushoutMDP.inl m₁ m₂).f s =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.f) (↾m₂.f)) (Sum.inl s) := by
  unfold pushoutMDP.inl; rfl

/-- Pointwise evaluation of `(pushoutMDP.inr m₁ m₂).f` as a quotient class. -/
@[simp] lemma pushoutMDP_inr_f {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂)
    (s : M₂.S) :
    (pushoutMDP.inr m₁ m₂).f s =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.f) (↾m₂.f)) (Sum.inr s) := by
  unfold pushoutMDP.inr; rfl

/-- Pointwise evaluation of `(pushoutMDP.inl m₁ m₂).g` as a quotient class. -/
@[simp] lemma pushoutMDP_inl_g {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂)
    (a : M₁.A) :
    (pushoutMDP.inl m₁ m₂).g a =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inl a) := by
  unfold pushoutMDP.inl; rfl

/-- Pointwise evaluation of `(pushoutMDP.inr m₁ m₂).g` as a quotient class. -/
@[simp] lemma pushoutMDP_inr_g {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂)
    (a : M₂.A) :
    (pushoutMDP.inr m₁ m₂).g a =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inr a) := by
  unfold pushoutMDP.inr; rfl

/-- Evaluation of `(pushoutMDP m₁ m₂).ψ` on quotient classes from `M₁.A`. -/
@[simp] lemma pushoutMDP_ψ_mk_inl {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₁ : M₁.A) :
    (pushoutMDP m₁ m₂).ψ
        (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inl a₁)) =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.f) (↾m₂.f)) (Sum.inl (M₁.ψ a₁)) := rfl

/-- Evaluation of `(pushoutMDP m₁ m₂).ψ` on quotient classes from `M₂.A`. -/
@[simp] lemma pushoutMDP_ψ_mk_inr {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₂ : M₂.A) :
    (pushoutMDP m₁ m₂).ψ
        (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inr a₂)) =
      Quot.mk (Limits.Types.Pushout.Rel (↾m₁.f) (↾m₂.f)) (Sum.inr (M₂.ψ a₂)) := rfl

/-- Evaluation of `(pushoutMDP m₁ m₂).ψ` on actions coming from `M₁`. -/
lemma pushoutMDP_ψ_inl {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₁ : M₁.A) :
    (pushoutMDP m₁ m₂).ψ ((pushoutMDP.inl m₁ m₂).g a₁) =
      (pushoutMDP.inl m₁ m₂).f (M₁.ψ a₁) :=
  MDP.compat_ψ_apply (pushoutMDP.inl m₁ m₂) a₁

/-- Evaluation of `(pushoutMDP m₁ m₂).ψ` on actions coming from `M₂`. -/
lemma pushoutMDP_ψ_inr {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₂ : M₂.A) :
    (pushoutMDP m₁ m₂).ψ ((pushoutMDP.inr m₁ m₂).g a₂) =
      (pushoutMDP.inr m₁ m₂).f (M₂.ψ a₂) :=
  MDP.compat_ψ_apply (pushoutMDP.inr m₁ m₂) a₂

/-- Evaluation of `(pushoutMDP m₁ m₂).T` on quotient classes from `M₁.A`. -/
@[simp] lemma pushoutMDP_T_mk_inl {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₁ : M₁.A) :
    (pushoutMDP m₁ m₂).T
        (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inl a₁)) =
      (M₁.T a₁).map (pushoutMDP.inl m₁ m₂).f := by
  rw [← pushoutMDP_inl_g m₁ m₂ a₁]; exact (pushoutMDP.inl m₁ m₂).compat_T a₁

/-- Evaluation of `(pushoutMDP m₁ m₂).T` on quotient classes from `M₂.A`. -/
@[simp] lemma pushoutMDP_T_mk_inr {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₂ : M₂.A) :
    (pushoutMDP m₁ m₂).T
        (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inr a₂)) =
      (M₂.T a₂).map (pushoutMDP.inr m₁ m₂).f := by
  rw [← pushoutMDP_inr_g m₁ m₂ a₂]; exact (pushoutMDP.inr m₁ m₂).compat_T a₂

/-- Evaluation of `(pushoutMDP m₁ m₂).T` on actions coming from `M₁`. -/
lemma pushoutMDP_T_inl {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₁ : M₁.A) :
    (pushoutMDP m₁ m₂).T ((pushoutMDP.inl m₁ m₂).g a₁) =
      (M₁.T a₁).map (pushoutMDP.inl m₁ m₂).f :=
  (pushoutMDP.inl m₁ m₂).compat_T a₁

/-- Evaluation of `(pushoutMDP m₁ m₂).T` on actions coming from `M₂`. -/
lemma pushoutMDP_T_inr {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₂ : M₂.A) :
    (pushoutMDP m₁ m₂).T ((pushoutMDP.inr m₁ m₂).g a₂) =
      (M₂.T a₂).map (pushoutMDP.inr m₁ m₂).f :=
  (pushoutMDP.inr m₁ m₂).compat_T a₂

/-- Evaluation of `(pushoutMDP m₁ m₂).R` on quotient classes from `M₁.A`. -/
@[simp] lemma pushoutMDP_R_mk_inl {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₁ : M₁.A) :
    (pushoutMDP m₁ m₂).R
        (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inl a₁)) = M₁.R a₁ := rfl

/-- Evaluation of `(pushoutMDP m₁ m₂).R` on quotient classes from `M₂.A`. -/
@[simp] lemma pushoutMDP_R_mk_inr {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₂ : M₂.A) :
    (pushoutMDP m₁ m₂).R
        (Quot.mk (Limits.Types.Pushout.Rel (↾m₁.g) (↾m₂.g)) (Sum.inr a₂)) = M₂.R a₂ := rfl

/-- Evaluation of `(pushoutMDP m₁ m₂).R` on actions coming from `M₁`. -/
lemma pushoutMDP_R_inl {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₁ : M₁.A) :
    (pushoutMDP m₁ m₂).R ((pushoutMDP.inl m₁ m₂).g a₁) = M₁.R a₁ :=
  MDP.compat_R_apply (pushoutMDP.inl m₁ m₂) a₁

/-- Evaluation of `(pushoutMDP m₁ m₂).R` on actions coming from `M₂`. -/
lemma pushoutMDP_R_inr {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a₂ : M₂.A) :
    (pushoutMDP m₁ m₂).R ((pushoutMDP.inr m₁ m₂).g a₂) = M₂.R a₂ :=
  MDP.compat_R_apply (pushoutMDP.inr m₁ m₂) a₂

/-- Commutativity of the pushout square $m_1 \gg \mathrm{inl} = m_2 \gg \mathrm{inr}$. -/
@[reassoc]
lemma pushoutMDP.condition {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    m₁ ≫ pushoutMDP.inl m₁ m₂ = m₂ ≫ pushoutMDP.inr m₁ m₂ := by
  ext x
  · rw [MDP.comp_f_apply, MDP.comp_f_apply, pushoutMDP_inl_f, pushoutMDP_inr_f]
    exact Quot.sound (Limits.Types.Pushout.Rel.inl_inr x)
  · rw [MDP.comp_g_apply, MDP.comp_g_apply, pushoutMDP_inl_g, pushoutMDP_inr_g]
    exact Quot.sound (Limits.Types.Pushout.Rel.inl_inr x)

/-- Every state in `pushoutMDP m₁ m₂` lies in the image of `inl.f` or `inr.f`. -/
theorem pushoutMDP_jointly_surjective_S {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (s : (pushoutMDP m₁ m₂).S) :
    (∃ s₁ : M₁.S, (pushoutMDP.inl m₁ m₂).f s₁ = s) ∨
      (∃ s₂ : M₂.S, (pushoutMDP.inr m₁ m₂).f s₂ = s) :=
  Quot.inductionOn s fun
    | Sum.inl s₁ => Or.inl ⟨s₁, pushoutMDP_inl_f m₁ m₂ s₁⟩
    | Sum.inr s₂ => Or.inr ⟨s₂, pushoutMDP_inr_f m₁ m₂ s₂⟩

/-- Every action in `pushoutMDP m₁ m₂` lies in the image of `inl.g` or `inr.g`. -/
theorem pushoutMDP_jointly_surjective_A {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (a : (pushoutMDP m₁ m₂).A) :
    (∃ a₁ : M₁.A, (pushoutMDP.inl m₁ m₂).g a₁ = a) ∨
      (∃ a₂ : M₂.A, (pushoutMDP.inr m₁ m₂).g a₂ = a) :=
  Quot.inductionOn a fun
    | Sum.inl a₁ => Or.inl ⟨a₁, pushoutMDP_inl_g m₁ m₂ a₁⟩
    | Sum.inr a₂ => Or.inr ⟨a₂, pushoutMDP_inr_g m₁ m₂ a₂⟩

end PushoutConstruction

section PushoutColimit

/-- Pushout cocone on `m₁, m₂` with vertex `pushoutMDP m₁ m₂`. -/
@[expose] noncomputable def pushoutMDP.cocone {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) : Limits.PushoutCocone m₁ m₂ :=
  Limits.PushoutCocone.mk (pushoutMDP.inl m₁ m₂) (pushoutMDP.inr m₁ m₂)
    (pushoutMDP.condition m₁ m₂)

/-- Left leg of `pushoutMDP.cocone m₁ m₂`. -/
lemma pushoutMDP_cocone_inl {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    (pushoutMDP.cocone m₁ m₂).inl = pushoutMDP.inl m₁ m₂ := rfl

/-- Right leg of `pushoutMDP.cocone m₁ m₂`. -/
lemma pushoutMDP_cocone_inr {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    (pushoutMDP.cocone m₁ m₂).inr = pushoutMDP.inr m₁ m₂ := rfl

private noncomputable def pushoutMDP.desc {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (s : Limits.PushoutCocone m₁ m₂) :
    pushoutMDP m₁ m₂ ⟶ s.pt where
  f := Quot.lift (Sum.elim s.inl.f s.inr.f)
    (fun _ _ h ↦ by
      cases h with | inl_inr s₃ =>
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        exact congr_fun (congrArg MDP.Hom.f s.condition) s₃)
  g := Quot.lift (Sum.elim s.inl.g s.inr.g)
    (fun _ _ h ↦ by
      cases h with | inl_inr a₃ =>
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        exact congr_fun (congrArg MDP.Hom.g s.condition) a₃)
  measurable_f := fun E hE ↦ by
    rw [pushoutMDP_measS]
    exact ⟨by change MeasurableSet (s.inl.f ⁻¹' E); exact s.inl.measurable_f hE,
      by change MeasurableSet (s.inr.f ⁻¹' E); exact s.inr.measurable_f hE⟩
  compat_ψ := funext fun a ↦ Quot.inductionOn a fun
    | Sum.inl a₁ => MDP.compat_ψ_apply s.inl a₁
    | Sum.inr a₂ => MDP.compat_ψ_apply s.inr a₂
  compat_T := fun a ↦ Quot.inductionOn a fun
    | Sum.inl a₁ => by
      rw [pushoutMDP_T_mk_inl]; dsimp only [Sum.elim_inl]; rw [s.inl.compat_T a₁]; symm
      refine probabilityMeasure_map_comp (M₁.T a₁) (pushoutMDP.inl m₁ m₂).measurable_f
        (fun E hE ↦ ?_)
      change MeasurableSet (s.inl.f ⁻¹' E) ∧ MeasurableSet (s.inr.f ⁻¹' E)
      exact ⟨s.inl.measurable_f hE, s.inr.measurable_f hE⟩
    | Sum.inr a₂ => by
      rw [pushoutMDP_T_mk_inr]; dsimp only [Sum.elim_inr]; rw [s.inr.compat_T a₂]; symm
      refine probabilityMeasure_map_comp (M₂.T a₂) (pushoutMDP.inr m₁ m₂).measurable_f
        (fun E hE ↦ ?_)
      change MeasurableSet (s.inl.f ⁻¹' E) ∧ MeasurableSet (s.inr.f ⁻¹' E)
      exact ⟨s.inl.measurable_f hE, s.inr.measurable_f hE⟩
  compat_R := funext fun a ↦ Quot.inductionOn a fun
    | Sum.inl a₁ => (MDP.compat_R_apply s.inl a₁).symm
    | Sum.inr a₂ => (MDP.compat_R_apply s.inr a₂).symm

/-- The pushout cocone `pushoutMDP.cocone m₁ m₂` is a colimit cocone in `MDP`. -/
noncomputable def pushoutMDP.isColimit {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) : Limits.IsColimit (pushoutMDP.cocone m₁ m₂) :=
  Limits.PushoutCocone.IsColimit.mk _ (pushoutMDP.desc m₁ m₂)
    (fun _ ↦ by ext x <;> (unfold pushoutMDP.desc; simp))
    (fun _ ↦ by ext x <;> (unfold pushoutMDP.desc; simp))
    (fun s k hk₁ hk₂ ↦ by
      ext x
      · rcases pushoutMDP_jointly_surjective_S m₁ m₂ x with ⟨s₁, rfl⟩ | ⟨s₂, rfl⟩
        · have hf := congr_fun (congrArg MDP.Hom.f hk₁) s₁
          rw [MDP.comp_f_apply] at hf; exact hf.trans (by unfold pushoutMDP.desc; simp)
        · have hf := congr_fun (congrArg MDP.Hom.f hk₂) s₂
          rw [MDP.comp_f_apply] at hf; exact hf.trans (by unfold pushoutMDP.desc; simp)
      · rcases pushoutMDP_jointly_surjective_A m₁ m₂ x with ⟨a₁, rfl⟩ | ⟨a₂, rfl⟩
        · have hg := congr_fun (congrArg MDP.Hom.g hk₁) a₁
          rw [MDP.comp_g_apply] at hg; exact hg.trans (by unfold pushoutMDP.desc; simp)
        · have hg := congr_fun (congrArg MDP.Hom.g hk₂) a₂
          rw [MDP.comp_g_apply] at hg; exact hg.trans (by unfold pushoutMDP.desc; simp))

/-- `pushoutMDP m₁ m₂` together with `pushoutMDP.inl` and `pushoutMDP.inr` forms an
`IsPushout` square in `MDP`. -/
theorem pushoutMDP.isPushout {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) :
    CategoryTheory.IsPushout m₁ m₂ (pushoutMDP.inl m₁ m₂) (pushoutMDP.inr m₁ m₂) :=
  CategoryTheory.IsPushout.of_isColimit (pushoutMDP.isColimit m₁ m₂)

/-- The category `MDP` has all pushouts. -/
instance instHasPushoutsMDP : Limits.HasPushouts (MDP.{u, v}) :=
  @Limits.hasPushouts_of_hasColimit_span (MDP.{u, v}) _ fun {_ _ _} f g ↦
    ⟨⟨⟨pushoutMDP.cocone f g, pushoutMDP.isColimit f g⟩⟩⟩

end PushoutColimit

section GluingSubprocesses

/-- Any isomorphism in `MDP` is a subprocess morphism. -/
theorem isSubprocessMor_of_isIso {M₁ M₂ : MDP.{u, v}} (e : M₁ ⟶ M₂) [IsIso e] :
    IsSubprocessMor e := by
  rw [isSubprocessMor_iff]
  exact ⟨(MDP.bijective_f_of_isIso e).injective, (MDP.bijective_g_of_isIso e).injective⟩

/-- Left-leg gluing of subprocesses: if $m_2 \colon \mathcal{M}_3 \to \mathcal{M}_2$ is a
subprocess morphism, then $\mathrm{inl} \colon \mathcal{M}_1 \to \mathcal{M}_1 \cup_{\mathcal{M}_3}
\mathcal{M}_2$ is a subprocess morphism. -/
theorem isSubprocessMor_pushoutMDP_inl {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (hm₂ : IsSubprocessMor m₂) :
    IsSubprocessMor (pushoutMDP.inl m₁ m₂) := by
  rw [isSubprocessMor_iff] at hm₂ ⊢
  have : Mono (↾m₂.f) := (mono_iff_injective (↾m₂.f)).2 hm₂.1
  have : Mono (↾m₂.g) := (mono_iff_injective (↾m₂.g)).2 hm₂.2
  refine ⟨fun s₁ s₂ h ↦ ?_, fun a₁ a₂ h ↦ ?_⟩
  · rw [pushoutMDP_inl_f, pushoutMDP_inl_f] at h
    exact (mono_iff_injective (Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f))).1 inferInstance h
  · rw [pushoutMDP_inl_g, pushoutMDP_inl_g] at h
    exact (mono_iff_injective (Limits.Types.Pushout.inl (↾m₁.g) (↾m₂.g))).1 inferInstance h

/-- Right-leg gluing of subprocesses: if $m_1 \colon \mathcal{M}_3 \to \mathcal{M}_1$ is a
subprocess morphism, then $\mathrm{inr} \colon \mathcal{M}_2 \to \mathcal{M}_1 \cup_{\mathcal{M}_3}
\mathcal{M}_2$ is a subprocess morphism. -/
theorem isSubprocessMor_pushoutMDP_inr {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (hm₁ : IsSubprocessMor m₁) :
    IsSubprocessMor (pushoutMDP.inr m₁ m₂) := by
  rw [isSubprocessMor_iff] at hm₁ ⊢
  have : Mono (↾m₁.f) := (mono_iff_injective (↾m₁.f)).2 hm₁.1
  have : Mono (↾m₁.g) := (mono_iff_injective (↾m₁.g)).2 hm₁.2
  refine ⟨fun s₁ s₂ h ↦ ?_, fun a₁ a₂ h ↦ ?_⟩
  · rw [pushoutMDP_inr_f, pushoutMDP_inr_f] at h
    exact (mono_iff_injective (Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f))).1 inferInstance h
  · rw [pushoutMDP_inr_g, pushoutMDP_inr_g] at h
    exact (mono_iff_injective (Limits.Types.Pushout.inr (↾m₁.g) (↾m₂.g))).1 inferInstance h

/-- Left-leg gluing for an arbitrary pushout square: if $m_2$ is a subprocess morphism, then
`inl` is a subprocess morphism. -/
theorem isSubprocessMor_of_isPushout_left {M₁ M₂ M₃ P : MDP.{u, v}}
    {m₁ : M₃ ⟶ M₁} {m₂ : M₃ ⟶ M₂} {inl : M₁ ⟶ P} {inr : M₂ ⟶ P}
    (h : CategoryTheory.IsPushout m₁ m₂ inl inr) (hm₂ : IsSubprocessMor m₂) :
    IsSubprocessMor inl := by
  rw [← (pushoutMDP.isPushout m₁ m₂).inl_isoIsPushout_hom _ _ h]
  exact (isSubprocessMor_pushoutMDP_inl m₁ m₂ hm₂).comp (isSubprocessMor_of_isIso _)

/-- Right-leg gluing for an arbitrary pushout square: if $m_1$ is a subprocess morphism, then
`inr` is a subprocess morphism. -/
theorem isSubprocessMor_of_isPushout_right {M₁ M₂ M₃ P : MDP.{u, v}}
    {m₁ : M₃ ⟶ M₁} {m₂ : M₃ ⟶ M₂} {inl : M₁ ⟶ P} {inr : M₂ ⟶ P}
    (h : CategoryTheory.IsPushout m₁ m₂ inl inr) (hm₁ : IsSubprocessMor m₁) :
    IsSubprocessMor inr := by
  rw [← (pushoutMDP.isPushout m₁ m₂).inr_isoIsPushout_hom _ _ h]
  exact (isSubprocessMor_pushoutMDP_inr m₁ m₂ hm₁).comp (isSubprocessMor_of_isIso _)

/-- If $\mathcal{M}_3$ is a subprocess of $\mathcal{M}_1$ and $\mathcal{M}_2$, then there exist
witnessing subprocess morphisms $m_1, m_2$ and a pushout MDP $\mathcal{M}$ into which both
$\mathcal{M}_1$ and $\mathcal{M}_2$ embed as subprocesses. -/
theorem isSubprocess_pushout_of_isSubprocess {M₁ M₂ M₃ : MDP.{u, v}}
    (h₁ : IsSubprocess M₃ M₁) (h₂ : IsSubprocess M₃ M₂) :
    ∃ (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (M : MDP.{u, v}) (inl : M₁ ⟶ M) (inr : M₂ ⟶ M),
      CategoryTheory.IsPushout m₁ m₂ inl inr ∧ IsSubprocessMor inl ∧ IsSubprocessMor inr := by
  rw [isSubprocess_iff] at h₁ h₂
  rcases h₁ with ⟨m₁, hm₁⟩; rcases h₂ with ⟨m₂, hm₂⟩
  exact ⟨m₁, m₂, pushoutMDP m₁ m₂, pushoutMDP.inl m₁ m₂, pushoutMDP.inr m₁ m₂,
    pushoutMDP.isPushout m₁ m₂,
    isSubprocessMor_pushoutMDP_inl m₁ m₂ (isSubprocessMor_iff.mpr hm₂),
    isSubprocessMor_pushoutMDP_inr m₁ m₂ (isSubprocessMor_iff.mpr hm₁)⟩

/-- Concrete subprocess gluing on `pushoutMDP m₁ m₂`. -/
theorem isSubprocess_pushoutMDP {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (hm₁ : IsSubprocessMor m₁) (hm₂ : IsSubprocessMor m₂) :
    IsSubprocess M₁ (pushoutMDP m₁ m₂) ∧ IsSubprocess M₂ (pushoutMDP m₁ m₂) :=
  ⟨isSubprocess_iff.mpr ⟨pushoutMDP.inl m₁ m₂,
      isSubprocessMor_iff.mp (isSubprocessMor_pushoutMDP_inl m₁ m₂ hm₂)⟩,
    isSubprocess_iff.mpr ⟨pushoutMDP.inr m₁ m₂,
      isSubprocessMor_iff.mp (isSubprocessMor_pushoutMDP_inr m₁ m₂ hm₁)⟩⟩

end GluingSubprocesses

section FullnessAndFiniteness

/-- Any isomorphism in `MDP` is a full subprocess morphism. -/
theorem isFullSubprocessMor_of_isIso {M₁ M₂ : MDP.{u, v}} (e : M₁ ⟶ M₂) [IsIso e] :
    IsFullSubprocessMor e := by
  rw [isFullSubprocessMor_iff]
  refine ⟨isSubprocessMor_iff.mp (isSubprocessMor_of_isIso e), fun a₂ _ _ ↦ ?_⟩
  exact (MDP.bijective_g_of_isIso e).surjective a₂

/-- Forward-preserving fullness: if $m_1 \colon \mathcal{M}_3 \to \mathcal{M}_1$ is a full
subprocess morphism, then the right pushout inclusion $\mathrm{inr} \colon \mathcal{M}_2 \to
\mathcal{M}_1 \cup_{\mathcal{M}_3} \mathcal{M}_2$ is also a full subprocess morphism. -/
theorem isFullSubprocessMor_pushoutMDP_inr {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (hm₁ : IsFullSubprocessMor m₁) :
    IsFullSubprocessMor (pushoutMDP.inr m₁ m₂) := by
  have hm₁_sub : IsSubprocessMor m₁ := isSubprocessMor_iff.mpr (isFullSubprocessMor_iff.mp hm₁).1
  have hinr_sub : IsSubprocessMor (pushoutMDP.inr m₁ m₂) :=
    isSubprocessMor_pushoutMDP_inr m₁ m₂ hm₁_sub
  rw [isFullSubprocessMor_iff]
  refine ⟨isSubprocessMor_iff.mp hinr_sub, fun a s₂ hψ ↦ ?_⟩
  rcases pushoutMDP_jointly_surjective_A m₁ m₂ a with ⟨a₁, rfl⟩ | ⟨a₂, rfl⟩
  · rw [pushoutMDP_ψ_inl] at hψ
    have hmono : Mono (↾m₁.f) :=
      (mono_iff_injective (↾m₁.f)).2 (isSubprocessMor_iff.mp hm₁_sub).1
    have heq :
        Limits.Types.Pushout.inl (↾m₁.f) (↾m₂.f) (M₁.ψ a₁) =
          Limits.Types.Pushout.inr (↾m₁.f) (↾m₂.f) s₂ := by
      rw [pushoutMDP_inl_f, pushoutMDP_inr_f] at hψ
      exact hψ
    rw [Limits.Types.Pushout.inl_eq_inr_iff] at heq
    obtain ⟨s₃, hs₃, _⟩ := heq
    obtain ⟨a₃, ha₃⟩ := (isFullSubprocessMor_iff.mp hm₁).2 a₁ s₃ hs₃.symm
    refine ⟨m₂.g a₃, ?_⟩
    have hcond := congr_fun (congrArg MDP.Hom.g (pushoutMDP.condition m₁ m₂)) a₃
    simp only [MDP.comp_g_apply] at hcond
    rw [← hcond, ha₃]
  · exact ⟨a₂, rfl⟩

/-- Forward-preserving fullness for an arbitrary pushout square: if $m_1$ is a full subprocess
morphism, then `inr` is a full subprocess morphism. -/
theorem isFullSubprocessMor_of_isPushout_right {M₁ M₂ M₃ P : MDP.{u, v}}
    {m₁ : M₃ ⟶ M₁} {m₂ : M₃ ⟶ M₂} {inl : M₁ ⟶ P} {inr : M₂ ⟶ P}
    (h : CategoryTheory.IsPushout m₁ m₂ inl inr) (hm₁ : IsFullSubprocessMor m₁) :
    IsFullSubprocessMor inr := by
  let e : pushoutMDP m₁ m₂ ≅ P := (pushoutMDP.isPushout m₁ m₂).isoIsPushout _ _ h
  have hcomp : pushoutMDP.inr m₁ m₂ ≫ e.hom = inr :=
    (pushoutMDP.isPushout m₁ m₂).inr_isoIsPushout_hom _ _ h
  rw [← hcomp]
  exact (isFullSubprocessMor_pushoutMDP_inr m₁ m₂ hm₁).comp (isFullSubprocessMor_of_isIso e.hom)

/-- Finite state spaces induce a `Fintype` structure on `(pushoutMDP m₁ m₂).S`. -/
@[instance_reducible]
noncomputable def fintype_pushoutMDP_S {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) [Finite M₁.S] [Finite M₂.S] :
    Fintype (pushoutMDP m₁ m₂).S :=
  have : Finite (pushoutMDP m₁ m₂).S := Finite.of_surjective _ Quot.mk_surjective
  Fintype.ofFinite _

/-- Finite action spaces induce a `Fintype` structure on `(pushoutMDP m₁ m₂).A`. -/
@[instance_reducible]
noncomputable def fintype_pushoutMDP_A {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) [Finite M₁.A] [Finite M₂.A] :
    Fintype (pushoutMDP m₁ m₂).A :=
  have : Finite (pushoutMDP m₁ m₂).A := Finite.of_surjective _ Quot.mk_surjective
  Fintype.ofFinite _

/-- Countable state spaces with measurable singletons induce `MeasurableSingletonClass` on the
pushout state space `(pushoutMDP m₁ m₂).S`. -/
theorem measurableSingletonClass_pushoutMDP {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) [Countable M₁.S] [Countable M₂.S]
    [MeasurableSingletonClass M₁.S] [MeasurableSingletonClass M₂.S] :
    MeasurableSingletonClass (pushoutMDP m₁ m₂).S :=
  ⟨fun _ ↦ ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩⟩

/-- If $\psi_1$ and $\psi_2$ are surjective, then `(pushoutMDP m₁ m₂).ψ` is surjective. -/
theorem surjective_ψ_pushoutMDP {M₁ M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂)
    (h₁ : Function.Surjective M₁.ψ) (h₂ : Function.Surjective M₂.ψ) :
    Function.Surjective (pushoutMDP m₁ m₂).ψ := by
  intro s
  rcases pushoutMDP_jointly_surjective_S m₁ m₂ s with ⟨s₁, rfl⟩ | ⟨s₂, rfl⟩
  · obtain ⟨a₁, ha₁⟩ := h₁ s₁
    exact ⟨(pushoutMDP.inl m₁ m₂).g a₁, by rw [pushoutMDP_ψ_inl, ha₁]⟩
  · obtain ⟨a₂, ha₂⟩ := h₂ s₂
    exact ⟨(pushoutMDP.inr m₁ m₂).g a₂, by rw [pushoutMDP_ψ_inr, ha₂]⟩

end FullnessAndFiniteness

section PushoutComparison

/-- Functorial comparison morphism $\mathcal{M}_1 \cup_{\mathcal{M}_3} \mathcal{M}_2 \to
\mathcal{M}_1' \cup_{\mathcal{M}_3} \mathcal{M}_2$ induced by $h_1 \colon \mathcal{M}_1 \to
\mathcal{M}_1'$. -/
noncomputable def pushoutMDP_map {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁') :
    pushoutMDP m₁ m₂ ⟶ pushoutMDP (m₁ ≫ h₁) m₂ :=
  (pushoutMDP.isColimit m₁ m₂).desc
    (Limits.PushoutCocone.mk
      (h₁ ≫ pushoutMDP.inl (m₁ ≫ h₁) m₂)
      (pushoutMDP.inr (m₁ ≫ h₁) m₂)
      (by rw [← Category.assoc]; exact pushoutMDP.condition (m₁ ≫ h₁) m₂))

/-- Compatibility of `pushoutMDP_map` with the left inclusion `inl`. -/
@[reassoc (attr := simp)]
lemma inl_comp_pushoutMDP_map {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁') :
    pushoutMDP.inl m₁ m₂ ≫ pushoutMDP_map m₁ m₂ h₁ =
      h₁ ≫ pushoutMDP.inl (m₁ ≫ h₁) m₂ :=
  (pushoutMDP.isColimit m₁ m₂).fac _ Limits.WalkingSpan.left

/-- Compatibility of `pushoutMDP_map` with the right inclusion `inr`. -/
@[reassoc (attr := simp)]
lemma inr_comp_pushoutMDP_map {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁') :
    pushoutMDP.inr m₁ m₂ ≫ pushoutMDP_map m₁ m₂ h₁ =
      pushoutMDP.inr (m₁ ≫ h₁) m₂ :=
  (pushoutMDP.isColimit m₁ m₂).fac _ Limits.WalkingSpan.right

/-- The right comparison square formed by `h₁` and `pushoutMDP_map m₁ m₂ h₁` is a pushout
square in `MDP`. -/
theorem isPushout_pushoutMDP_map {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) (h₁ : M₁ ⟶ M₁') :
    CategoryTheory.IsPushout h₁ (pushoutMDP.inl m₁ m₂)
      (pushoutMDP.inl (m₁ ≫ h₁) m₂) (pushoutMDP_map m₁ m₂ h₁) :=
  CategoryTheory.IsPushout.of_left
    (by simpa [inr_comp_pushoutMDP_map] using pushoutMDP.isPushout (m₁ ≫ h₁) m₂)
    (inl_comp_pushoutMDP_map m₁ m₂ h₁).symm
    (pushoutMDP.isPushout m₁ m₂)

/-- Whenever $h_1 \colon \mathcal{M}_1 \to \mathcal{M}_1'$ is a full subprocess morphism, the
induced pushout comparison map `pushoutMDP_map m₁ m₂ h₁` is a full subprocess morphism. -/
theorem isFullSubprocessMor_pushoutMDP_map {M₁ M₁' M₂ M₃ : MDP.{u, v}}
    (m₁ : M₃ ⟶ M₁) (m₂ : M₃ ⟶ M₂) {h₁ : M₁ ⟶ M₁'} (hh₁ : IsFullSubprocessMor h₁) :
    IsFullSubprocessMor (pushoutMDP_map m₁ m₂ h₁) :=
  isFullSubprocessMor_of_isPushout_right (isPushout_pushoutMDP_map m₁ m₂ h₁) hh₁

end PushoutComparison

end Papers.arxiv_2408_13376
