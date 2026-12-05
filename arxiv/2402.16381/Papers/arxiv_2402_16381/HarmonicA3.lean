module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16381.CodazziDefs
public import Papers.arxiv_2402_16381.MetricLieProduct
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Harmonic Curvature for `{n, a3, α}` (`a ≠ α`): Codazzi Form and Initial Ricci Identities

First part of Section 6 of Aberaouze–Boucetta (`arXiv:2402.16381v1`): orthogonal `{n, a3}`
splitting and trace helpers, single-eigenvalue Codazzi bracket structure `\eqref{b3a}`,
vanishing of `u₀`, `y`, and `ric(e, e)` (`main.tex:1637-1640`), and the `ric(eb, f₀)` formula
forcing `X ≠ 0` (`main.tex:1684-1687`).

## Main declarations

- `codazzi_a3_single_bracket_form`: single-eigenvalue `{n, a3, α}` (`a ≠ α`) Codazzi bracket
  decomposition `\eqref{b3a}` (`main.tex:1625-1633`).
- `ricciBilin_a3_self_e_and_u0_eq_zero`: vanishing of `u₀`, `y`, and `ric(e, e)` on a Lie algebra
  satisfying `\eqref{b3a}` (`main.tex:1637-1640, 1670-1671`).
- `ricciBilin_a3_eb_f`: formula `ric(eb, f₀) = (1 / ρ) (|X|² + tr(ad_X^H))` and `X ≠ 0`
  (`main.tex:1684-1687`).

## Source correspondence

- `main.tex:1625-1633`: `codazzi_a3_single_bracket_form`.
- `main.tex:1637-1640`: `ricciBilin_a3_self_e_and_u0_eq_zero`.
- `main.tex:1684-1687`: `ricciBilin_a3_eb_f`.

## Formalization Notes

1. `main.tex:1661` (proof of Proposition at line 1637): `ad_u^* e` omits its `f`-component
   `-(ρ^2 / 3) ⟨u_0, u⟩ f`, which cancels `+(ρ^4 / 9) |u_0|^2` in `ric(e, e)` before using the
   Jacobi identity. On any Lie algebra satisfying `\eqref{b3a}` with `ρ ≠ 0`, the Jacobi identity
   on `(e, eb, f)` and `(u_0, e, eb)` directly forces `u_0 = 0` and `y = 0`, so both `u_0 = 0`
   and `ric(e, e) = -(ρ^4 / 36) |u_0|^2` (`0 = 0`) hold unconditionally
   (`ricciBilin_a3_self_e_and_u0_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16381

/-! ### 1. Orthogonal `{n, a3}` Splitting Helpers and Single-Eigenvalue Codazzi Form -/

section A3SplittingHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem mkA3ZeroDecomp {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {e f₀ eb : V} (htop : U ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) :
    ∃ A₀ : V →ₗ[ℝ] V,
      IsA3EigenspaceDecomp g A₀ (fun _ : Unit ↦ U) e f₀ eb (fun _ ↦ 0) 0 := by
  have hebe : g eb e = 1 := (hg.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hg.eq f₀ e).trans hef₀
  let A₀ : V →ₗ[ℝ] V :=
    (LinearMap.toSpanSingleton ℝ V e).comp (g.flip f₀) +
      (LinearMap.toSpanSingleton ℝ V f₀).comp (g.flip e)
  have hA₀ : ∀ x : V, A₀ x = g x f₀ • e + g x e • f₀ := fun _ ↦ rfl
  refine ⟨A₀, (isA3EigenspaceDecomp_iff g A₀ (fun _ : Unit ↦ U) e f₀ eb (fun _ ↦ 0) 0).mpr
    ⟨fun x y ↦ ?_, Function.injective_of_subsingleton _, by simpa using htop,
      fun _ u hu ↦ horth u hu, hee, heb, hef₀, hebf₀, heeb, hf₀f₀,
      fun _ u hu ↦ by simp [hA₀, (horth u hu).1, (horth u hu).2.1],
      by simp [hA₀, hef₀, hee], by simp [hA₀, hf₀f₀, hf₀e], by simp [hA₀, hebf₀, hebe]⟩⟩
  simp only [hA₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hg.eq e y, hg.eq f₀ y]
  ring

private theorem a3_sub_mem {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {e f₀ eb : V} (htop : U ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) (x : V) :
    x - g x eb • e - g x f₀ • f₀ - g x e • eb ∈ U := by
  obtain ⟨_, hdec⟩ := mkA3ZeroDecomp hg htop horth hee heb hef₀ hebf₀ heeb hf₀f₀
  simpa using hdec.sub_mem_iSup hg x

/-- Positive definiteness of a Lorentzian bilinear form `g` on the orthogonal complement `U` of a
3-dimensional Lorentzian `{n, a3}` frame `{e, f₀, eb}`. -/
theorem a3_pos {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzianBilin g)
    {e f₀ eb : V} (htop : U ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) :
    ∀ u ∈ U, u ≠ 0 → 0 < g u u := by
  obtain ⟨_, hdec⟩ := mkA3ZeroDecomp hg.symm htop horth hee heb hef₀ hebf₀ heeb hf₀f₀
  exact fun u hu hne ↦ hdec.pos_of_mem_iSup hg u (by simpa using hu) hne

/-- Membership characterization for `U` in an orthogonal `{n, a3}` splitting
`U ⊕ span{e, f₀, eb} = ⊤`. -/
theorem a3_mem_iff {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {e f₀ eb : V} (htop : U ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) (x : V) :
    x ∈ U ↔ g x e = 0 ∧ g x f₀ = 0 ∧ g x eb = 0 :=
  ⟨fun hx ↦ horth x hx, fun ⟨hxe, hxf₀, hxeb⟩ ↦ by
    simpa [hxe, hxf₀, hxeb] using a3_sub_mem hg htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ x⟩

/-- Extensionality of vectors in `V = U ⊕ span{e, f₀, eb}` via `g`-pairings against `e`, `f₀`,
`eb`, and `U`. -/
theorem a3_eq_of_pairings {U : Submodule ℝ V} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hpos : ∀ u ∈ U, u ≠ 0 → 0 < g u u) {e f₀ eb : V}
    (htop : U ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u ∈ U, g u e = 0 ∧ g u f₀ = 0 ∧ g u eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1) {x y : V}
    (he : g x e = g y e) (hf₀ : g x f₀ = g y f₀) (heb' : g x eb = g y eb)
    (hU : ∀ u ∈ U, g x u = g y u) : x = y := by
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  have hmem : x - y ∈ U := (a3_mem_iff hg htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ (x - y)).mpr
    ⟨by simp [map_sub, LinearMap.sub_apply, he], by simp [map_sub, LinearMap.sub_apply, hf₀],
     by simp [map_sub, LinearMap.sub_apply, heb']⟩
  by_contra hne
  have hp := hpos (x - y) hmem hne
  have hz : g (x - y) (x - y) = 0 := by
    rw [map_sub (g (x - y)) x y, hg.eq (x - y) x, hg.eq (x - y) y, hU (x - y) hmem, sub_self]
  linarith

private theorem a3_basis_and_trace [FiniteDimensional ℝ V] {H : Type*} [AddCommGroup H]
    [Module ℝ H] [FiniteDimensional ℝ H] {gH : LinearMap.BilinForm ℝ H} (hgH : IsEuclideanBilin gH)
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (ιH : H →ₗ[ℝ] V) (hiso : ∀ u v : H, g (ιH u) (ιH v) = gH u v) {e f₀ eb : V}
    (htop : LinearMap.range ιH ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (ιH u) e = 0 ∧ g (ιH u) f₀ = 0 ∧ g (ιH u) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (bH : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H)
    (hbH : ∀ i j, gH (bH i) (bH j) = if i = j then 1 else 0) :
    (∀ T : V →ₗ[ℝ] V, LinearMap.trace ℝ V T =
      g (T e) eb + g (T f₀) f₀ + g (T eb) e + ∑ i, g (T (ιH (bH i))) (ιH (bH i))) ∧
    (∀ S : H →ₗ[ℝ] H, ∑ i, gH (S (bH i)) (bH i) = LinearMap.trace ℝ H S) := by
  have hebe : g eb e = 1 := (hg.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hg.eq f₀ e).trans hef₀
  have hf₀eb : g f₀ eb = 0 := (hg.eq f₀ eb).trans hebf₀
  let v : Fin (Module.finrank ℝ H) ⊕ Fin 3 → V :=
    Sum.elim (fun i ↦ ιH (bH i)) ![e, f₀, eb]
  let d : Fin (Module.finrank ℝ H) ⊕ Fin 3 → V :=
    Sum.elim (fun i ↦ ιH (bH i)) ![eb, f₀, e]
  have hpair : ∀ p q, g (d p) (v q) = if p = q then 1 else 0 := by
    rintro (i | i) (j | j)
    · simp only [d, v, Sum.elim_inl, hiso, hbH, Sum.inl.injEq]
    · simp only [d, v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      fin_cases j <;> [exact (horth (bH i)).1; exact (horth (bH i)).2.1; exact (horth (bH i)).2.2]
    · simp only [d, v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [hg.eq]
      fin_cases i <;> [exact (horth (bH j)).2.2; exact (horth (bH j)).2.1; exact (horth (bH j)).1]
    · simp only [d, v, Sum.elim_inr, Sum.inr.injEq]
      fin_cases i <;> fin_cases j <;>
        simp [hee, heb, hef₀, hebf₀, heeb, hf₀f₀, hebe, hf₀e, hf₀eb]
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
    have hk := congrArg (fun z ↦ g (d k) z) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, hpair, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ := by
    have hrng : Set.range v = (ιH '' Set.range bH) ∪ {e, f₀, eb} := by
      ext z; constructor
      · rintro ⟨i | j, rfl⟩
        · exact Or.inl ⟨bH i, ⟨i, rfl⟩, rfl⟩
        · fin_cases j <;> simp [v]
      · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | rfl | rfl | rfl)
        exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr 0, rfl⟩, ⟨Sum.inr 1, rfl⟩, ⟨Sum.inr 2, rfl⟩]
    rw [hrng, Submodule.span_union, ← Submodule.map_span, bH.span_eq, Submodule.map_top, htop]
  let B : Module.Basis (Fin (Module.finrank ℝ H) ⊕ Fin 3) ℝ V := Module.Basis.mk hli hsp.ge
  have hB : ∀ k, B k = v k := Module.Basis.mk_apply hli hsp.ge
  have hd : ∀ k, g.dualBasis hnd B k = d k := fun k ↦ by
    refine sub_eq_zero.mp (hnd.1 _ fun z ↦ ?_)
    have hzk : ∀ q, g (g.dualBasis hnd B k) (B q) = g (d k) (B q) := fun q ↦ by
      rw [LinearMap.BilinForm.apply_dualBasis_left, hB, hpair]
      by_cases hqk : q = k <;> simp [hqk, Ne.symm]
    have hle : Submodule.span ℝ (Set.range B) ≤ LinearMap.ker (g (g.dualBasis hnd B k - d k)) :=
      Submodule.span_le.mpr fun x hx ↦ by
        obtain ⟨q, rfl⟩ := hx
        exact LinearMap.mem_ker.mpr (by rw [map_sub, LinearMap.sub_apply, hzk q, sub_self])
    exact LinearMap.mem_ker.mp (hle (B.span_eq ▸ Submodule.mem_top))
  refine ⟨fun T ↦ ?_, fun S ↦ ?_⟩
  · rw [← LinearMap.BilinForm.metricTrace_compLeft g hnd T,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd _ B]
    simp only [LinearMap.BilinForm.compLeft_apply, hB, hd, Fintype.sum_sum_type,
      Fin.sum_univ_three, v, d, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [← LinearMap.BilinForm.metricTrace_compLeft gH hgH.nondegenerate S,
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal gH hgH.nondegenerate _ bH
        (fun _ ↦ 1) (fun _ ↦ one_pow 2) hbH]
    simp

/-- Parseval identity for inner-product pairings along a `gH`-orthonormal basis `bH`. -/
theorem sum_onb_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gH : LinearMap.BilinForm ℝ V} (hgH : gH.IsSymm) (bH : Module.Basis ι ℝ V)
    (hbH : ∀ i j, gH (bH i) (bH j) = if i = j then 1 else 0) (u v : V) :
    ∑ i, gH u (bH i) * gH v (bH i) = gH u v := by
  have hu : ∀ i, bH.repr u i = gH u (bH i) := fun i ↦ by
    conv_rhs => rw [← bH.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbH,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [← bH.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hu,
    hgH.eq (bH _) v]

end A3SplittingHelpers

private theorem lie_comm_neg {L : Type*} [LieRing L] (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

private theorem coe_add_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (u v : H) : ((u + v : H) : L) = (u : L) + (v : L) := rfl
private theorem coe_sub_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (u v : H) : ((u - v : H) : L) = (u : L) - (v : L) := rfl
private theorem coe_neg_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (u : H) : ((-u : H) : L) = -(u : L) := rfl
private theorem coe_smul_sub {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    (c : ℝ) (u : H) : ((c • u : H) : L) = c • (u : L) := rfl

section SingleEigenvalueCodazzi

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Single-eigenvalue `{n, a3, α}` (`a ≠ α`) Codazzi bracket structure `\eqref{b3a}`: when a
`g`-self-adjoint Codazzi operator `A` on a Lorentzian Lie algebra `(L, g)` has type `{n, a3}`
with a single spatial eigenspace `H` of eigenvalue `α ≠ a`, `H` is a Lie subalgebra with
Euclidean restricted metric and the Lie bracket on `L = H ⊕ span{e, f₀, eb}` takes the form
`\eqref{b3a}` (`main.tex:1625-1633`). -/
theorem codazzi_a3_single_bracket_form {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    {A : L →ₗ[ℝ] L} {H : Submodule ℝ L} {e f₀ eb : L} {α a : ℝ}
    (hdec : IsA3EigenspaceDecomp g A (fun _ : Unit ↦ H) e f₀ eb (fun _ : Unit ↦ α) a)
    (haα : a ≠ α) (hCod : IsCodazziOp g hg.nondegenerate A) :
    ∃ (H' : LieSubalgebra ℝ L), H'.toSubmodule = H ∧ IsEuclideanBilin (subalgebraBilin g H') ∧
      ∃ (x y z : ℝ) (X Y Z T U u₀ : H') (A₀ B₀ C₀ : H' →ₗ[ℝ] H'),
        IsGSkewAdjoint (subalgebraBilin g H') A₀ ∧
        IsGSkewAdjoint (subalgebraBilin g H') B₀ ∧
        IsGSkewAdjoint (subalgebraBilin g H') C₀ ∧
        X = (a - α) • ((a - α) • Y + (2 : ℝ) • T + (2 / 3 : ℝ) • u₀) ∧
        Z = -(a - α) • ((a - α) • Y + (2 : ℝ) • T) ∧
        U = (2 * (a - α)) • Y + (3 : ℝ) • T + u₀ ∧
        ⁅e, eb⁆ = x • e + y • f₀ ∧
        ⁅e, f₀⁆ = (5 * y) • e ∧
        ⁅eb, f₀⁆ = z • e - (2 * y) • eb - (1 / 2 * x) • f₀ + (u₀ : L) ∧
        (∀ u : H', ⁅e, (u : L)⁆ =
          g (X : L) (u : L) • e - ((a - α) ^ 2 / 3 * g (u₀ : L) (u : L)) • f₀ + (A₀ u : L)) ∧
        (∀ u : H', ⁅eb, (u : L)⁆ =
          g (Y : L) (u : L) • e + g (Z : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L)) ∧
        (∀ u : H', ⁅f₀, (u : L)⁆ =
          g (U : L) (u : L) • e + ((a - α) ^ 2 / 3 * g (u₀ : L) (u : L)) • eb -
            (2 * (a - α) / 3 * g (u₀ : L) (u : L)) • f₀ + (C₀ u : L)) := by
  have hρ : a - α ≠ 0 := sub_ne_zero.mpr haα
  have hsymm := hg.symm
  obtain ⟨hSA, hinj, htop, horth, hee, heb, hef₀, hebf₀, heeb, hf₀f₀,
    hAH, hAe, hAf₀, hAeb⟩ := (isA3EigenspaceDecomp_iff g A _ e f₀ eb _ a).mp hdec
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hsymm.eq f₀ e).trans hef₀
  have hf₀eb : g f₀ eb = 0 := (hsymm.eq f₀ eb).trans hebf₀
  have horth' : ∀ u ∈ H, g e u = 0 ∧ g f₀ u = 0 ∧ g eb u = 0 := fun u hu ↦
    ⟨(hsymm.eq e u).trans (horth () u hu).1, (hsymm.eq f₀ u).trans (horth () u hu).2.1,
     (hsymm.eq eb u).trans (horth () u hu).2.2⟩
  have hC := (isCodazziOp_iff_forall_codazziBracketEq hg.nondegenerate hSA).mp hCod
  have hsub : ∀ u ∈ H, ∀ v ∈ H, ⁅u, v⁆ ∈ H := by
    intro u hu v hv
    have hc1 := hC u v e; have hc2 := hC u v f₀; have hc3 := hC u v eb
    rw [codazziBracketEq_def, hAH () u hu, hAH () v hv, hAe] at hc1
    rw [codazziBracketEq_def, hAH () u hu, hAH () v hv, hAf₀] at hc2
    rw [codazziBracketEq_def, hAH () u hu, hAH () v hv, hAeb] at hc3
    simp only [smul_lie, lie_smul, map_smul, map_add,
      LinearMap.smul_apply, smul_eq_mul] at hc1 hc2 hc3
    have h1 : g ⁅u, v⁆ e = 0 := (mul_eq_zero.mp
      (show (a - α) * g ⁅u, v⁆ e = 0 by linarith)).resolve_left hρ
    have h2 : g ⁅u, v⁆ f₀ = 0 := (mul_eq_zero.mp
      (show (a - α) * g ⁅u, v⁆ f₀ = 0 by linarith)).resolve_left hρ
    have h3 : g ⁅u, v⁆ eb = 0 := (mul_eq_zero.mp
      (show (a - α) * g ⁅u, v⁆ eb = 0 by linarith)).resolve_left hρ
    exact (a3_mem_iff hsymm (by simpa using htop) (horth ()) hee heb hef₀ hebf₀ heeb hf₀f₀
      ⁅u, v⁆).mpr ⟨h1, h2, h3⟩
  let H' : LieSubalgebra ℝ L :=
    { H with lie_mem' := @fun u v hu hv ↦ hsub u hu v hv }
  have hpos : ∀ u ∈ H, u ≠ 0 → 0 < g u u := fun u hu hne ↦
    hdec.pos_of_mem_iSup hg u (by simpa using hu) hne
  have hEucl : IsEuclideanBilin (subalgebraBilin g H') :=
    isEuclideanBilin_subalgebraBilin hsymm H' hpos
  have hndH := hEucl.nondegenerate
  -- Equations on span{e, f₀, eb}
  have hll_eff := hC e f₀ f₀; have hll_efeb := hC e f₀ eb
  have hll_eebe := hC e eb e; have hll_eebf := hC e eb f₀; have hll_eebeb := hC e eb eb
  have hll_ebfeb := hC eb f₀ eb; have hll_ebff := hC eb f₀ f₀
  simp only [codazziBracketEq_def, hAe, hAf₀, hAeb, smul_lie, lie_smul, add_lie, lie_add,
    map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    lie_self, map_zero, LinearMap.zero_apply] at hll_eff hll_efeb hll_eebe hll_eebf
  simp only [codazziBracketEq_def, hAe, hAf₀, hAeb, smul_lie, lie_smul, add_lie, lie_add,
    map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    lie_self, map_zero, LinearMap.zero_apply] at hll_eebeb hll_ebfeb hll_ebff
  rw [← lie_skew f₀ eb, map_neg, LinearMap.neg_apply] at hll_efeb hll_eebeb hll_ebfeb
  rw [← lie_skew eb e, map_neg, LinearMap.neg_apply] at hll_eebe hll_ebfeb hll_ebff
  have hefe : g ⁅e, f₀⁆ e = 0 := by linarith
  have heebe : g ⁅e, eb⁆ e = 0 := by linarith
  have heff : g ⁅e, f₀⁆ f₀ = 0 := by linarith
  set x : ℝ := g ⁅e, eb⁆ eb
  set y : ℝ := g ⁅e, eb⁆ f₀
  set z : ℝ := g ⁅eb, f₀⁆ eb
  have hebff : g ⁅eb, f₀⁆ f₀ = -(1 / 2 : ℝ) * x := by linarith
  have hebfe : g ⁅eb, f₀⁆ e = -(2 * y) := by linarith
  have hefeb : g ⁅e, f₀⁆ eb = 5 * y := by linarith
  -- Skew-symmetry on H for ad_e, ad_f₀, ad_eb
  have hskew : ∀ u ∈ H, ∀ v ∈ H,
      g ⁅e, u⁆ v + g ⁅e, v⁆ u = 0 ∧ g ⁅f₀, u⁆ v + g ⁅f₀, v⁆ u = 0 ∧
        g ⁅eb, u⁆ v + g ⁅eb, v⁆ u = 0 := by
    intro u hu v hv
    have he1 := hC u e v; have he2 := hC v e u
    have hf1 := hC u f₀ v; have hf2 := hC v f₀ u
    have hb1 := hC u eb v; have hb2 := hC v eb u
    have h0 := hsub u hu v hv
    obtain ⟨huv_e, huv_f, huv_eb⟩ := horth () ⁅u, v⁆ h0
    have hvu_e : g ⁅v, u⁆ e = 0 := by
      rw [← lie_skew v u, map_neg, LinearMap.neg_apply, huv_e, neg_zero]
    have hvu_f : g ⁅v, u⁆ f₀ = 0 := by
      rw [← lie_skew v u, map_neg, LinearMap.neg_apply, huv_f, neg_zero]
    have hvu_eb : g ⁅v, u⁆ eb = 0 := by
      rw [← lie_skew v u, map_neg, LinearMap.neg_apply, huv_eb, neg_zero]
    simp only [codazziBracketEq_def, hAH () u hu, hAH () v hv, hAe, smul_lie, lie_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, huv_e, hvu_e,
      lie_comm_neg u e, lie_comm_neg v e, map_neg, LinearMap.neg_apply] at he1 he2
    simp only [codazziBracketEq_def, hAH () u hu, hAH () v hv, hAf₀, smul_lie,
      lie_smul, add_lie, lie_add, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, huv_e, huv_f, hvu_e, hvu_f, lie_comm_neg u e, lie_comm_neg v e,
      lie_comm_neg u f₀, lie_comm_neg v f₀, map_neg, LinearMap.neg_apply] at hf1 hf2
    simp only [codazziBracketEq_def, hAH () u hu, hAH () v hv, hAeb, smul_lie,
      lie_smul, add_lie, lie_add, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, huv_f, huv_eb, hvu_f, hvu_eb, lie_comm_neg u f₀, lie_comm_neg v f₀,
      lie_comm_neg u eb, lie_comm_neg v eb, map_neg, LinearMap.neg_apply] at hb1 hb2
    have s1 : g ⁅e, u⁆ v + g ⁅e, v⁆ u = 0 := (mul_eq_zero.mp
      (show (a - α) * (g ⁅e, u⁆ v + g ⁅e, v⁆ u) = 0 by linarith)).resolve_left hρ
    have s2 : g ⁅f₀, u⁆ v + g ⁅f₀, v⁆ u = 0 := (mul_eq_zero.mp
      (show (a - α) * (g ⁅f₀, u⁆ v + g ⁅f₀, v⁆ u) = 0 by linarith)).resolve_left hρ
    have s3 : g ⁅eb, u⁆ v + g ⁅eb, v⁆ u = 0 := (mul_eq_zero.mp
      (show (a - α) * (g ⁅eb, u⁆ v + g ⁅eb, v⁆ u) = 0 by linarith)).resolve_left hρ
    exact ⟨s1, s2, s3⟩
  -- Equations for single u ∈ H paired with span{e, f₀, eb}
  have hlh : ∀ u ∈ H,
      g ⁅e, f₀⁆ u = 0 ∧ g ⁅e, eb⁆ u = 0 ∧ g ⁅e, u⁆ e = 0 ∧
      g ⁅e, u⁆ f₀ = -((a - α) ^ 2 / 3) * g ⁅eb, f₀⁆ u ∧
      g ⁅f₀, u⁆ e = (a - α) ^ 2 / 3 * g ⁅eb, f₀⁆ u ∧
      g ⁅f₀, u⁆ f₀ = -(2 * (a - α) / 3) * g ⁅eb, f₀⁆ u ∧
      g ⁅e, u⁆ eb = (a - α) * ((a - α) * g ⁅eb, u⁆ eb + 2 * g ⁅eb, u⁆ f₀ +
        2 / 3 * g ⁅eb, f₀⁆ u) ∧
      g ⁅eb, u⁆ e = -(a - α) * ((a - α) * g ⁅eb, u⁆ eb + 2 * g ⁅eb, u⁆ f₀) ∧
      g ⁅f₀, u⁆ eb = 2 * (a - α) * g ⁅eb, u⁆ eb + 3 * g ⁅eb, u⁆ f₀ + g ⁅eb, f₀⁆ u := by
    intro u hu
    have q1 := hC e f₀ u; have q2 := hC e eb u; have q3 := hC f₀ eb u
    have q4 := hC e u e; have q5 := hC f₀ u f₀; have q6 := hC eb u eb
    have q7 := hC e u f₀; have q8 := hC f₀ u e; have q9 := hC e u eb
    have q10 := hC eb u e; have q11 := hC f₀ u eb; have q12 := hC eb u f₀
    simp only [codazziBracketEq_def, hAH () u hu, hAe, hAf₀, hAeb, smul_lie, lie_smul, add_lie,
      lie_add, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      lie_self, map_zero, LinearMap.zero_apply] at q1 q2 q3 q4 q5 q6
    simp only [codazziBracketEq_def, hAH () u hu, hAe, hAf₀, hAeb, smul_lie, lie_smul, add_lie,
      map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      lie_self, map_zero, LinearMap.zero_apply] at q7 q8 q9 q10 q11 q12
    rw [lie_comm_neg u e] at q4 q8 q10
    rw [lie_comm_neg u f₀] at q5 q7 q12
    rw [lie_comm_neg u eb] at q6 q9 q11
    rw [lie_comm_neg f₀ eb] at q3 q6 q11
    rw [lie_comm_neg eb e] at q10
    rw [lie_comm_neg f₀ e] at q8 q10
    simp only [map_neg, LinearMap.neg_apply] at q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
    have c_eue : g ⁅e, u⁆ e = 0 := (mul_eq_zero.mp
      (show (a - α) * g ⁅e, u⁆ e = 0 by linarith)).resolve_left hρ
    have c_efu : g ⁅e, f₀⁆ u = 0 := (mul_eq_zero.mp
      (show (a - α) * g ⁅e, f₀⁆ u = 0 by linarith)).resolve_left hρ
    have c_sum_ef : g ⁅f₀, u⁆ e + g ⁅e, u⁆ f₀ = 0 := (mul_eq_zero.mp
      (show (a - α) * (g ⁅f₀, u⁆ e + g ⁅e, u⁆ f₀) = 0 by linarith)).resolve_left hρ
    have c_eebu : g ⁅e, eb⁆ u = 0 := (mul_eq_zero.mp
      (show (a - α) * g ⁅e, eb⁆ u = 0 by linarith)).resolve_left hρ
    have c_fuf : (a - α) * g ⁅f₀, u⁆ f₀ = -2 * g ⁅f₀, u⁆ e := by linarith
    have c_fue : 3 * g ⁅f₀, u⁆ e = (a - α) ^ 2 * g ⁅eb, f₀⁆ u := by
      have hsub1 : g ⁅e, u⁆ eb + g ⁅eb, u⁆ e =
          2 * (a - α) * g ⁅eb, f₀⁆ u + 2 * g ⁅f₀, u⁆ f₀ := by linear_combination -q3 - c_eebu
      have hsub2 : (a - α) * (g ⁅e, u⁆ eb + g ⁅eb, u⁆ e) = -2 * g ⁅e, u⁆ f₀ := by
        linear_combination q9 + (a - α) * c_eebu
      linear_combination (1 / 2 : ℝ) * (a - α) * hsub1 - (1 / 2 : ℝ) * hsub2 + c_sum_ef + c_fuf
    have hfue_eq : g ⁅f₀, u⁆ e = (a - α) ^ 2 / 3 * g ⁅eb, f₀⁆ u := by linarith
    have heuf_eq : g ⁅e, u⁆ f₀ = -((a - α) ^ 2 / 3) * g ⁅eb, f₀⁆ u := by linarith
    have hfuf_eq : g ⁅f₀, u⁆ f₀ = -(2 * (a - α) / 3) * g ⁅eb, f₀⁆ u := by
      have hmul : (a - α) * (g ⁅f₀, u⁆ f₀ + 2 * (a - α) / 3 * g ⁅eb, f₀⁆ u) = 0 := by
        linear_combination c_fuf - (2 / 3 : ℝ) * c_fue
      linarith [(mul_eq_zero.mp hmul).resolve_left hρ]
    have hfueb_eq : g ⁅f₀, u⁆ eb = 2 * (a - α) * g ⁅eb, u⁆ eb + 3 * g ⁅eb, u⁆ f₀ +
        g ⁅eb, f₀⁆ u := by linear_combination -q6
    have hebue_eq : g ⁅eb, u⁆ e = -(a - α) * ((a - α) * g ⁅eb, u⁆ eb + 2 * g ⁅eb, u⁆ f₀) := by
      linear_combination (1 / 2 : ℝ) * q12 - (1 / 2 : ℝ) * (a - α) * hfueb_eq
    have heueb_eq : g ⁅e, u⁆ eb = (a - α) * ((a - α) * g ⁅eb, u⁆ eb + 2 * g ⁅eb, u⁆ f₀ +
        2 / 3 * g ⁅eb, f₀⁆ u) := by
      have hsub1 : g ⁅e, u⁆ eb + g ⁅eb, u⁆ e =
          2 * (a - α) * g ⁅eb, f₀⁆ u + 2 * g ⁅f₀, u⁆ f₀ := by linear_combination -q3 - c_eebu
      linear_combination hsub1 + 2 * hfuf_eq - hebue_eq
    exact ⟨c_efu, c_eebu, c_eue, heuf_eq, hfue_eq, hfuf_eq, heueb_eq, hebue_eq, hfueb_eq⟩
  -- Project vectors and operators onto H'
  let ιH : H' →ₗ[ℝ] L :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projH : L →ₗ[ℝ] H' :=
    { toFun := fun w ↦ ⟨w - g w eb • e - g w f₀ • f₀ - g w e • eb,
        a3_sub_mem hsymm (by simpa using htop) (horth ()) hee heb hef₀ hebf₀ heeb hf₀f₀ w⟩
      map_add' := fun w₁ w₂ ↦ by ext; simp [map_add]; module
      map_smul' := fun c w ↦ by ext; simp [map_smul, smul_eq_mul]; module }
  have hprojH_pair : ∀ (w : L) (u : H'), g (projH w : L) (u : L) = g w (u : L) := fun w u ↦ by
    obtain ⟨hue, huf, hueb⟩ := horth' u u.2
    simp [projH, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hue, huf, hueb]
  let mkVec (φ : L →ₗ[ℝ] ℝ) : H' := (subalgebraBilin g H').metricSharp hndH (φ.comp ιH)
  have hmkVec : ∀ (φ : L →ₗ[ℝ] ℝ) (u : H'), g (mkVec φ : L) (u : L) = φ u := fun φ u ↦
    (subalgebraBilin_apply g H' _ _).symm.trans
      ((subalgebraBilin g H').apply_metricSharp_apply hndH (φ.comp ιH) u)
  let u₀ : H' := projH ⁅eb, f₀⁆
  have hu₀_pair : ∀ u : H', g (u₀ : L) (u : L) = g ⁅eb, f₀⁆ (u : L) := hprojH_pair ⁅eb, f₀⁆
  let Y : H' := mkVec ((g.flip eb).comp (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L))
  let T : H' := mkVec ((g.flip f₀).comp (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L))
  have hY : ∀ u : H', g (Y : L) (u : L) = g ⁅eb, (u : L)⁆ eb := fun u ↦ hmkVec _ u
  have hT : ∀ u : H', g (T : L) (u : L) = g ⁅eb, (u : L)⁆ f₀ := fun u ↦ hmkVec _ u
  let X : H' := (a - α) • ((a - α) • Y + (2 : ℝ) • T + (2 / 3 : ℝ) • u₀)
  let Z : H' := -(a - α) • ((a - α) • Y + (2 : ℝ) • T)
  let U : H' := (2 * (a - α)) • Y + (3 : ℝ) • T + u₀
  let A₀ : H' →ₗ[ℝ] H' := projH.comp ((LieAlgebra.ad ℝ L e : L →ₗ[ℝ] L).comp ιH)
  let B₀ : H' →ₗ[ℝ] H' := projH.comp ((LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L).comp ιH)
  let C₀ : H' →ₗ[ℝ] H' := projH.comp ((LieAlgebra.ad ℝ L f₀ : L →ₗ[ℝ] L).comp ιH)
  have hA₀_skew : IsGSkewAdjoint (subalgebraBilin g H') A₀ :=
    (isGSkewAdjoint_iff _ A₀).mpr fun u v ↦ by
      rw [subalgebraBilin_apply, subalgebraBilin_apply, hsymm.eq (u : L) (A₀ v : L)]
      change g (projH ⁅e, (u : L)⁆ : L) (v : L) = -g (projH ⁅e, (v : L)⁆ : L) (u : L)
      rw [hprojH_pair, hprojH_pair]
      linarith [(hskew u u.2 v v.2).1]
  have hB₀_skew : IsGSkewAdjoint (subalgebraBilin g H') B₀ :=
    (isGSkewAdjoint_iff _ B₀).mpr fun u v ↦ by
      rw [subalgebraBilin_apply, subalgebraBilin_apply, hsymm.eq (u : L) (B₀ v : L)]
      change g (projH ⁅eb, (u : L)⁆ : L) (v : L) = -g (projH ⁅eb, (v : L)⁆ : L) (u : L)
      rw [hprojH_pair, hprojH_pair]
      linarith [(hskew u u.2 v v.2).2.2]
  have hC₀_skew : IsGSkewAdjoint (subalgebraBilin g H') C₀ :=
    (isGSkewAdjoint_iff _ C₀).mpr fun u v ↦ by
      rw [subalgebraBilin_apply, subalgebraBilin_apply, hsymm.eq (u : L) (C₀ v : L)]
      change g (projH ⁅f₀, (u : L)⁆ : L) (v : L) = -g (projH ⁅f₀, (v : L)⁆ : L) (u : L)
      rw [hprojH_pair, hprojH_pair]
      linarith [(hskew u u.2 v v.2).2.1]
  have hdecompL : ∀ w : L, w = g w eb • e + g w f₀ • f₀ + g w e • eb + (projH w : L) :=
    fun w ↦ by change w = _ + (w - g w eb • e - g w f₀ • f₀ - g w e • eb); abel
  have hproj_eq0 : ∀ {w : L}, (∀ u ∈ H, g w u = 0) → (projH w : L) = 0 := fun {w} hw ↦ by
    have h0 : projH w = 0 := hndH.1 (projH w) fun u ↦ by
      rw [subalgebraBilin_apply, hprojH_pair]; exact hw u u.2
    exact congrArg Subtype.val h0
  refine ⟨H', rfl, hEucl, x, y, z, X, Y, Z, T, U, u₀, A₀, B₀, C₀,
    hA₀_skew, hB₀_skew, hC₀_skew, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdecompL ⁅e, eb⁆, hproj_eq0 fun u hu ↦ (hlh u hu).2.1, heebe, zero_smul, add_zero, add_zero]
  · rw [hdecompL ⁅e, f₀⁆, hproj_eq0 fun u hu ↦ (hlh u hu).1, hefeb, heff, hefe]; module
  · rw [hdecompL ⁅eb, f₀⁆, hebff, hebfe]; change _ + _ + _ + (u₀ : L) = _; module
  · intro u
    have hXu : g (X : L) (u : L) = (a - α) * ((a - α) * g ⁅eb, (u : L)⁆ eb +
        2 * g ⁅eb, (u : L)⁆ f₀ + 2 / 3 * g ⁅eb, f₀⁆ (u : L)) := by
      simp only [X, coe_smul_sub, coe_add_sub, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hY u, hT u, hu₀_pair u]
    rw [hdecompL ⁅e, (u : L)⁆, (hlh u u.2).2.2.2.2.2.2.1, (hlh u u.2).2.2.2.1, (hlh u u.2).2.2.1,
      ← hXu, ← hu₀_pair u]
    change _ + _ + _ + (A₀ u : L) = _; module
  · intro u
    have hZu : g (Z : L) (u : L) =
        -(a - α) * ((a - α) * g ⁅eb, (u : L)⁆ eb + 2 * g ⁅eb, (u : L)⁆ f₀) := by
      simp only [Z, coe_smul_sub, coe_add_sub, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hY u, hT u]
    rw [hdecompL ⁅eb, (u : L)⁆, (hlh u u.2).2.2.2.2.2.2.2.1, ← hZu, ← hY u, ← hT u]
    change _ + _ + _ + (B₀ u : L) = _; module
  · intro u
    have hUu : g (U : L) (u : L) =
        2 * (a - α) * g ⁅eb, (u : L)⁆ eb + 3 * g ⁅eb, (u : L)⁆ f₀ + g ⁅eb, f₀⁆ (u : L) := by
      simp only [U, coe_add_sub, coe_smul_sub, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hY u, hT u, hu₀_pair u]
    rw [hdecompL ⁅f₀, (u : L)⁆, (hlh u u.2).2.2.2.2.2.2.2.2, (hlh u u.2).2.2.2.2.2.1,
      (hlh u u.2).2.2.2.2.1, ← hUu, ← hu₀_pair u]
    change _ + _ + _ + (C₀ u : L) = _; module

end SingleEigenvalueCodazzi

/-! ### 2. Propositions L1637 (`u₀ = 0, y = 0`) and L1684 (`ric(eb, f₀)` and `X ≠ 0`) -/

section InitialPropositions

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Proposition at `main.tex:1637-1640` (and `1670-1671`): on a Lorentzian Lie algebra `(L, g)`
splitting orthogonally as `H ⊕ span{e, f₀, eb}` with brackets `\eqref{b3a}` (`ρ = a - α ≠ 0`)
and `Ric(e) = a • e`, the Jacobi identity forces `u₀ = 0` and `y = 0`, and
`ric(e, e) = -((a - α) ^ 4 / 36) * g u₀ u₀` (`= 0`). -/
theorem ricciBilin_a3_self_e_and_u0_eq_zero {g : LinearMap.BilinForm ℝ L}
    (hg : IsLorentzianBilin g) (H : LieSubalgebra ℝ L) {e f₀ eb : L} {α a x y z : ℝ}
    {X Y Z T U u₀ : H} {A₀ B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hA₀ : IsGSkewAdjoint (subalgebraBilin g H) A₀)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (haα : a ≠ α) (hRice : ricciOp g hg.nondegenerate e = a • e)
    (heeb_lie : ⁅e, eb⁆ = x • e + y • f₀)
    (hef_lie : ⁅e, f₀⁆ = (5 * y) • e)
    (hebf_lie : ⁅eb, f₀⁆ = z • e - (2 * y) • eb - (1 / 2 * x) • f₀ + (u₀ : L))
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ =
      g (X : L) (u : L) • e - ((a - α) ^ 2 / 3 * g (u₀ : L) (u : L)) • f₀ + (A₀ u : L))
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e + g (Z : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ =
      g (U : L) (u : L) • e + ((a - α) ^ 2 / 3 * g (u₀ : L) (u : L)) • eb -
        (2 * (a - α) / 3 * g (u₀ : L) (u : L)) • f₀ + (C₀ u : L)) :
    ricciBilin g hg.nondegenerate e e = -((a - α) ^ 4 / 36) * g (u₀ : L) (u₀ : L) ∧
      u₀ = 0 ∧ y = 0 := by
  have hsymm := hg.symm
  have hρ : a - α ≠ 0 := sub_ne_zero.mpr haα
  have hEucl : IsEuclideanBilin (subalgebraBilin g H) :=
    isEuclideanBilin_subalgebraBilin hsymm H
      (a3_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb hef₀ hebf₀ heeb hf₀f₀)
  have horth' : ∀ u : H, g e (u : L) = 0 ∧ g f₀ (u : L) = 0 ∧ g eb (u : L) = 0 := fun u ↦
    ⟨(hsymm.eq e u).trans (horth u).1, (hsymm.eq f₀ u).trans (horth u).2.1,
     (hsymm.eq eb u).trans (horth u).2.2⟩
  -- Step A: Jacobi identity on (e, eb, f₀) gives A₀ u₀ = 0 and 3 y² = (ρ² / 3) g u₀ u₀
  have hj1 := lie_jacobi e eb f₀
  rw [hebf_lie, ← lie_skew f₀ e, hef_lie, heeb_lie] at hj1
  simp only [lie_add, lie_sub, lie_smul, lie_neg, lie_self, smul_zero, zero_sub,
    heeb_lie, hef_lie, heu_lie u₀, ← lie_skew eb e, ← lie_skew f₀ e] at hj1
  have hAu₀_norm : g (A₀ u₀ : L) (A₀ u₀ : L) = 0 := by
    have hp := congrArg (fun w ↦ g w (A₀ u₀ : L)) hj1
    simp only [map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul, (horth' (A₀ u₀)).1, (horth' (A₀ u₀)).2.1] at hp
    linarith
  have hAu₀ : A₀ u₀ = 0 := hEucl.eq_zero_iff.mp (by simpa [subalgebraBilin_apply] using hAu₀_norm)
  have hy_eq : 3 * y ^ 2 - (a - α) ^ 2 / 3 * g (u₀ : L) (u₀ : L) = 0 := by
    have hp := congrArg (fun w ↦ g w f₀) hj1
    simp only [map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul, hef₀, hf₀f₀, (horth (A₀ u₀)).2.1] at hp
    linarith
  -- Step B: Jacobi identity on (u₀, e, eb) paired with u₀ gives g u₀ u₀ = 0
  have hj2 := lie_jacobi (u₀ : L) e eb
  rw [heeb_lie, hebu_lie u₀, ← lie_skew (u₀ : L) e, heu_lie u₀, hAu₀] at hj2
  simp only [Submodule.coe_zero, add_zero, lie_add, lie_sub, lie_smul, lie_neg,
    lie_self, smul_zero, zero_add, ← lie_skew (u₀ : L) e, ← lie_skew (u₀ : L) f₀,
    ← lie_skew eb e, heu_lie u₀, heu_lie (B₀ u₀), hfu_lie u₀, heeb_lie, hef_lie, hebf_lie,
    hAu₀] at hj2
  have hCu₀_self : g (C₀ u₀ : L) (u₀ : L) = 0 := by
    have hsk := (isGSkewAdjoint_iff _ C₀).mp hC₀ u₀ u₀
    simp only [subalgebraBilin_apply, hsymm.eq (u₀ : L)] at hsk
    linarith
  have hABu₀ : g (A₀ (B₀ u₀) : L) (u₀ : L) = 0 := by
    have hsk := (isGSkewAdjoint_iff _ A₀).mp hA₀ (B₀ u₀) u₀
    simpa only [subalgebraBilin_apply, hAu₀, Submodule.coe_zero, map_zero, neg_zero] using hsk
  have hnorm_sq : (a - α) ^ 2 / 3 * g (u₀ : L) (u₀ : L) ^ 2 = 0 := by
    have hp := congrArg (fun w ↦ g w (u₀ : L)) hj2
    simp only [map_add, map_sub, map_neg, map_smul, map_zero,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, (horth' u₀).1, (horth' u₀).2.1, (horth' u₀).2.2,
      hCu₀_self, hABu₀] at hp
    linarith
  have hgu₀ : g (u₀ : L) (u₀ : L) = 0 := by
    have hρ2 : (a - α) ^ 2 / 3 ≠ 0 := div_ne_zero (pow_ne_zero 2 hρ) (by norm_num)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm_sq).resolve_left hρ2)
  have hu₀ : u₀ = 0 := hEucl.eq_zero_iff.mp (by simpa [subalgebraBilin_apply] using hgu₀)
  have hy : y = 0 := by
    rw [hgu₀] at hy_eq
    exact sq_eq_zero_iff.mp (by linarith)
  have hric_ee : ricciBilin g hg.nondegenerate e e = 0 := by
    rw [← apply_ricciOp, hRice, map_smul, LinearMap.smul_apply, hee, smul_eq_mul, mul_zero]
  exact ⟨by rw [hric_ee, hgu₀, mul_zero], hu₀, hy⟩

/-- Trace decomposition on `L = H ⊕ span{e, f₀, eb}` in terms of an orthonormal basis `bH` of `H`
and the null-unit `{n, a3}` frame `{e, f₀, eb}`. -/
theorem a3_subalgebra_trace {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) {e f₀ eb : L}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (bH : Module.Basis (Fin (Module.finrank ℝ H)) ℝ H)
    (hbH : ∀ i j, subalgebraBilin g H (bH i) (bH j) = if i = j then 1 else 0) :
    (∀ T : L →ₗ[ℝ] L, LinearMap.trace ℝ L T =
      g (T e) eb + g (T f₀) f₀ + g (T eb) e + ∑ i, g (T (bH i : L)) (bH i : L)) ∧
    (∀ S : H →ₗ[ℝ] H, ∑ i, g (S (bH i) : L) (bH i : L) = LinearMap.trace ℝ H S) := by
  have hpos := a3_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb hef₀ hebf₀ heeb hf₀f₀
  have hEucl := isEuclideanBilin_subalgebraBilin hg.symm H hpos
  let ιH : H →ₗ[ℝ] L :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrng : LinearMap.range ιH = H.toSubmodule := by
    ext x; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨htrL, htrH⟩ := a3_basis_and_trace hEucl hg.symm hg.nondegenerate ιH
    (fun u v ↦ (subalgebraBilin_apply g H u v).symm) (hrng.symm ▸ htop)
    horth hee heb hef₀ hebf₀ heeb hf₀f₀ bH hbH
  exact ⟨htrL, fun S ↦ by simp_rw [← subalgebraBilin_apply g H]; exact htrH S⟩

/-- Mean curvature vector `meanCurvVec` and operator `adJ` formulas on `L = H ⊕ span{e, f₀, eb}`
under the `{n, a3}` bracket `\eqref{b3abis}` (`main.tex:1694-1715, 2935-2960`). -/
theorem a3_b3abis_adJ_and_mean {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) {e f₀ eb : L} {x z : ℝ} {X Y T U : H} {A₀ B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hA₀ : IsGSkewAdjoint (subalgebraBilin g H) A₀)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H) B₀)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (heeb_lie : ⁅e, eb⁆ = x • e) (hef_lie : ⁅e, f₀⁆ = 0)
    (hebf_lie : ⁅eb, f₀⁆ = z • e - (1 / 2 * x) • f₀)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L))
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) :
    let hnd := hg.nondegenerate
    let hEucl := isEuclideanBilin_subalgebraBilin hg.symm H
      (a3_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb hef₀ hebf₀ heeb hf₀f₀)
    meanCurvVec g hnd =
        -(3 / 2 * x) • e + Subtype.val (meanCurvVec (subalgebraBilin g H) hEucl.nondegenerate) ∧
      adJ g hnd e e = 0 ∧ adJ g hnd e f₀ = 0 ∧ adJ g hnd e eb = -(X : L) ∧
      (∀ u : H, adJ g hnd e (u : L) = g (X : L) (u : L) • e) ∧
      adJ g hnd f₀ e = 0 ∧ adJ g hnd f₀ f₀ = (1 / 2 * x) • e ∧
      adJ g hnd f₀ eb = -(1 / 2 * x) • f₀ + (T : L) ∧
      (∀ u : H, adJ g hnd f₀ (u : L) = -g (T : L) (u : L) • e) ∧
      adJ g hnd eb e = x • e + (X : L) ∧ adJ g hnd eb f₀ = -z • e + (U : L) ∧
      adJ g hnd eb eb = -x • eb + z • f₀ + (Y : L) ∧
      (∀ u : H, adJ g hnd eb (u : L) =
        -g (Y : L) (u : L) • e - g (X : L) (u : L) • eb - g (U : L) (u : L) • f₀) ∧
      (∀ u : H, adJ g hnd (u : L) e = -(A₀ u : L)) ∧
      (∀ u : H, adJ g hnd (u : L) f₀ = -(C₀ u : L)) ∧
      (∀ u : H, adJ g hnd (u : L) eb = -(B₀ u : L)) ∧
      (∀ u v : H, adJ g hnd (u : L) (v : L) =
        -g (u : L) (B₀ v : L) • e - g (u : L) (A₀ v : L) • eb - g (u : L) (C₀ v : L) • f₀ +
          Subtype.val (adJ (subalgebraBilin g H) hEucl.nondegenerate u v)) := by
  have hsymm := hg.symm
  have hnd := hg.nondegenerate
  have hpos := a3_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb hef₀ hebf₀ heeb hf₀f₀
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H hpos
  have hndH := hEucl.nondegenerate
  obtain ⟨bH, hbH⟩ := hEucl.exists_orthonormal_basis
  obtain ⟨htrL, htrH⟩ := a3_subalgebra_trace hg H htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ bH hbH
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hsymm.eq f₀ e).trans hef₀
  have hf₀eb : g f₀ eb = 0 := (hsymm.eq f₀ eb).trans hebf₀
  have horth' : ∀ u : H, g e (u : L) = 0 ∧ g f₀ (u : L) = 0 ∧ g eb (u : L) = 0 := fun u ↦
    ⟨(hsymm.eq e u).trans (horth u).1, (hsymm.eq f₀ u).trans (horth u).2.1,
     (hsymm.eq eb u).trans (horth u).2.2⟩
  have eqL := fun {p q : L} ↦ a3_eq_of_pairings hsymm hpos htop
    (fun u hu ↦ horth ⟨u, hu⟩) hee heb hef₀ hebf₀ heeb hf₀f₀ (x := p) (y := q)
  have hskA : ∀ u v : H, g (u : L) (A₀ v : L) = -g (A₀ u : L) (v : L) := fun u v ↦ by
    have h := (isGSkewAdjoint_iff _ A₀).mp hA₀ u v; simp only [subalgebraBilin_apply] at h; linarith
  have hskB : ∀ u v : H, g (u : L) (B₀ v : L) = -g (B₀ u : L) (v : L) := fun u v ↦ by
    have h := (isGSkewAdjoint_iff _ B₀).mp hB₀ u v; simp only [subalgebraBilin_apply] at h; linarith
  have hskC : ∀ u v : H, g (u : L) (C₀ v : L) = -g (C₀ u : L) (v : L) := fun u v ↦ by
    have h := (isGSkewAdjoint_iff _ C₀).mp hC₀ u v; simp only [subalgebraBilin_apply] at h; linarith
  let H₀ := meanCurvVec (subalgebraBilin g H) hndH
  have hmean : meanCurvVec g hnd = -(3 / 2 * x) • e + (H₀ : L) := eqL
    (by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅e, (bH i : L)⁆ (bH i : L) = 0 := by
        simp_rw [show ∀ i, g ⁅e, (bH i : L)⁆ (bH i : L) = g (A₀ (bH i) : L) (bH i : L) from
          fun i ↦ by rw [heu_lie (bH i)]; simp [(horth' (bH i)).1]]
        rw [htrH A₀]
        exact trace_eq_zero_of_isGSkewAdjoint hEucl.symm hndH hA₀
      simp [hef_lie, heeb_lie, hee, (horth H₀).1, hsum])
    (by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅f₀, (bH i : L)⁆ (bH i : L) = 0 := by
        simp_rw [show ∀ i, g ⁅f₀, (bH i : L)⁆ (bH i : L) = g (C₀ (bH i) : L) (bH i : L) from
          fun i ↦ by rw [hfu_lie (bH i)]; simp [(horth' (bH i)).1]]
        rw [htrH C₀]
        exact trace_eq_zero_of_isGSkewAdjoint hEucl.symm hndH hC₀
      simp [lie_comm_neg f₀ e, lie_comm_neg f₀ eb, hef_lie, hebf_lie, hee, hef₀, hf₀e,
        (horth H₀).2.1, hsum])
    (by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅eb, (bH i : L)⁆ (bH i : L) = 0 := by
        simp_rw [show ∀ i, g ⁅eb, (bH i : L)⁆ (bH i : L) = g (B₀ (bH i) : L) (bH i : L) from
          fun i ↦ by
            rw [hebu_lie (bH i)]
            simp [(horth' (bH i)).1, (horth' (bH i)).2.1, (horth' (bH i)).2.2]]
        rw [htrH B₀]
        exact trace_eq_zero_of_isGSkewAdjoint hEucl.symm hndH hB₀
      simp only [LieAlgebra.ad_apply, lie_comm_neg eb e, heeb_lie, hebf_lie, lie_self,
        map_neg, map_sub, map_add, map_smul, map_zero, LinearMap.neg_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul, heeb, hef₀, hf₀f₀, (horth H₀).2.2, hsum]
      ring)
    (fun v hv ↦ by
      rw [apply_meanCurvVec, htrL]
      have hsum : ∑ i, g ⁅v, (bH i : L)⁆ (bH i : L) =
          LinearMap.trace ℝ H (LieAlgebra.ad ℝ H ⟨v, hv⟩ : H →ₗ[ℝ] H) :=
        htrH (LieAlgebra.ad ℝ H ⟨v, hv⟩ : H →ₗ[ℝ] H)
      have hv_H₀ : g (-(3 / 2 * x) • e + (H₀ : L)) v =
          LinearMap.trace ℝ H (LieAlgebra.ad ℝ H ⟨v, hv⟩ : H →ₗ[ℝ] H) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          (horth' ⟨v, hv⟩).1, mul_zero, zero_add]
        simpa only [subalgebraBilin_apply] using
          apply_meanCurvVec (subalgebraBilin g H) hndH ⟨v, hv⟩
      rw [hv_H₀]
      simp only [LieAlgebra.ad_apply, lie_comm_neg v e, lie_comm_neg v f₀, lie_comm_neg v eb,
        heu_lie ⟨v, hv⟩, hfu_lie ⟨v, hv⟩, hebu_lie ⟨v, hv⟩, map_neg, map_add, map_sub,
        map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, heeb, hef₀, hebe, hee, hf₀e,
        (horth (A₀ ⟨v, hv⟩)).2.2, (horth (C₀ ⟨v, hv⟩)).2.1, (horth (B₀ ⟨v, hv⟩)).1, hsum]
      ring)
  refine ⟨hmean, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eqL (by simp [apply_adJ]) (by simp [apply_adJ, hef_lie])
      (by simp [apply_adJ, heeb_lie, hee])
      (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, hee, (horth' ⟨_, _⟩).1])
  · exact eqL (by simp [apply_adJ, lie_comm_neg f₀ e, hef_lie]) (by simp [apply_adJ])
      (by simp [apply_adJ, lie_comm_neg f₀ eb, hebf_lie, hee, hef₀])
      (fun v hv ↦ by simp [apply_adJ, hfu_lie ⟨v, hv⟩, hee, (horth' ⟨_, _⟩).1])
  · exact eqL (by simp [apply_adJ, lie_comm_neg eb e, heeb_lie, hee, (horth X).1])
      (by simp [apply_adJ, hebf_lie, hee, hef₀, (horth X).2.1]) (by simp [apply_adJ, (horth X).2.2])
      (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, hee, heeb, hef₀, (horth' ⟨_, _⟩).1])
  · intro u; exact eqL
      (by simp [apply_adJ, lie_comm_neg (u : L) e, heu_lie u, hee, (horth' (A₀ u)).1])
      (by simp [apply_adJ, lie_comm_neg (u : L) f₀, hfu_lie u, hee, hef₀, (horth' (C₀ u)).1])
      (by simp [apply_adJ, lie_comm_neg (u : L) eb, hebu_lie u, hee, heeb, hef₀,
        (horth' (B₀ u)).1])
      (fun v hv ↦ by simp [apply_adJ, (horth' ⟨⁅(u : L), v⁆, H.lie_mem u.2 hv⟩).1,
        (horth' ⟨v, hv⟩).1])
  · exact eqL (by simp [apply_adJ]) (by simp [apply_adJ, hef_lie])
      (by simp [apply_adJ, heeb_lie, hf₀e])
      (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, hf₀e, (horth' ⟨_, _⟩).2.1])
  · exact eqL (by simp [apply_adJ, lie_comm_neg f₀ e, hef_lie, hee]) (by simp [apply_adJ, hef₀])
      (by simp [apply_adJ, lie_comm_neg f₀ eb, hebf_lie, hf₀e, hf₀f₀, heeb])
      (fun v hv ↦ by simp [apply_adJ, hfu_lie ⟨v, hv⟩, hf₀e, (horth' ⟨_, _⟩).2.1,
        (horth' ⟨v, hv⟩).1])
  · exact eqL (by simp [apply_adJ, lie_comm_neg eb e, heeb_lie, hf₀e, (horth T).1])
      (by simp [apply_adJ, hebf_lie, hf₀e, hf₀f₀, (horth T).2.1])
      (by simp [apply_adJ, (horth T).2.2, hf₀eb])
      (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, hf₀e, hf₀eb, hf₀f₀,
        (horth' ⟨_, _⟩).2.1, (horth' ⟨v, hv⟩).2.1])
  · intro u; exact eqL
      (by simp [apply_adJ, lie_comm_neg (u : L) e, heu_lie u, hf₀e, (horth' (A₀ u)).2.1, hee])
      (by simp [apply_adJ, lie_comm_neg (u : L) f₀, hfu_lie u, hf₀e, (horth' (C₀ u)).2.1, hef₀])
      (by simp [apply_adJ, lie_comm_neg (u : L) eb, hebu_lie u, hf₀e, hf₀eb, hf₀f₀,
        (horth' (B₀ u)).2.1, heeb])
      (fun v hv ↦ by simp [apply_adJ, (horth' ⟨⁅(u : L), v⁆, H.lie_mem u.2 hv⟩).2.1,
        (horth' ⟨v, hv⟩).1])
  · exact eqL (by simp [apply_adJ, hee, (horth X).1])
      (by simp [apply_adJ, hef_lie, hef₀, (horth X).2.1])
      (by simp [apply_adJ, heeb_lie, hebe, heeb, (horth X).2.2])
      (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, hebe, (horth' ⟨_, _⟩).2.2,
        (horth' ⟨v, hv⟩).1])
  · exact eqL (by simp [apply_adJ, lie_comm_neg f₀ e, hef_lie, hee, (horth U).1])
      (by simp [apply_adJ, hef₀, (horth U).2.1])
      (by simp [apply_adJ, lie_comm_neg f₀ eb, hebf_lie, hebe, hebf₀, heeb, (horth U).2.2])
      (fun v hv ↦ by simp [apply_adJ, hfu_lie ⟨v, hv⟩, hebe, (horth' ⟨_, _⟩).2.2,
        (horth' ⟨v, hv⟩).1])
  · exact eqL (by simp [apply_adJ, lie_comm_neg eb e, heeb_lie, hebe, hf₀e, (horth Y).1])
      (by simp [apply_adJ, hebf_lie, hebe, hebf₀, hf₀f₀, (horth Y).2.1])
      (by simp [apply_adJ, heb, hf₀eb, (horth Y).2.2])
      (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, hebe, heb, hebf₀, (horth' ⟨_, _⟩).2.2,
        (horth' ⟨v, hv⟩).2.2, (horth' ⟨v, hv⟩).2.1])
  · intro u; exact eqL
      (by simp [apply_adJ, lie_comm_neg (u : L) e, heu_lie u, hebe, (horth' (A₀ u)).2.2, hee, hf₀e])
      (by simp [apply_adJ, lie_comm_neg (u : L) f₀, hfu_lie u, hebe, (horth' (C₀ u)).2.2,
        hef₀, hebf₀, hf₀f₀])
      (by simp [apply_adJ, lie_comm_neg (u : L) eb, hebu_lie u, hebe, heb, hebf₀, hf₀eb,
        (horth' (B₀ u)).2.2, heeb])
      (fun v hv ↦ by simp [apply_adJ, (horth' ⟨⁅(u : L), v⁆, H.lie_mem u.2 hv⟩).2.2,
        (horth' ⟨v, hv⟩).1, (horth' ⟨v, hv⟩).2.1, (horth' ⟨v, hv⟩).2.2])
  · intro u; exact eqL (by simp [apply_adJ, (horth (A₀ u)).1])
      (by simp [apply_adJ, hef_lie, (horth (A₀ u)).2.1])
      (by simp [apply_adJ, heeb_lie, (horth u).1, (horth (A₀ u)).2.2])
      (fun v hv ↦ by simp [apply_adJ, heu_lie ⟨v, hv⟩, (horth u).1, hskA u ⟨v, hv⟩])
  · intro u; exact eqL (by simp [apply_adJ, lie_comm_neg f₀ e, hef_lie, (horth (C₀ u)).1])
      (by simp [apply_adJ, (horth (C₀ u)).2.1])
      (by simp [apply_adJ, lie_comm_neg f₀ eb, hebf_lie, (horth u).1, (horth u).2.1,
        (horth (C₀ u)).2.2])
      (fun v hv ↦ by simp [apply_adJ, hfu_lie ⟨v, hv⟩, (horth u).1, hskC u ⟨v, hv⟩])
  · intro u; exact eqL (by simp [apply_adJ, lie_comm_neg eb e, heeb_lie, (horth u).1,
        (horth (B₀ u)).1])
      (by simp [apply_adJ, hebf_lie, (horth u).1, (horth u).2.1, (horth (B₀ u)).2.1])
      (by simp [apply_adJ, (horth (B₀ u)).2.2])
      (fun v hv ↦ by simp [apply_adJ, hebu_lie ⟨v, hv⟩, (horth u).1, (horth u).2.1,
        (horth u).2.2, hskB u ⟨v, hv⟩])
  · intro u v; exact eqL
      (by simp [apply_adJ, lie_comm_neg (v : L) e, heu_lie v, (horth u).1, hee, hebe, hf₀e,
        (horth (adJ (subalgebraBilin g H) hndH u v)).1])
      (by simp [apply_adJ, lie_comm_neg (v : L) f₀, hfu_lie v, (horth u).1, hef₀, hebf₀, hf₀f₀,
        (horth (adJ (subalgebraBilin g H) hndH u v)).2.1])
      (by simp [apply_adJ, lie_comm_neg (v : L) eb, hebu_lie v, (horth u).1, (horth u).2.1,
        (horth u).2.2, heeb, heb, hf₀eb, (horth (adJ (subalgebraBilin g H) hndH u v)).2.2])
      (fun w hw ↦ by
        have hJ := apply_adJ (subalgebraBilin g H) hndH u v ⟨w, hw⟩
        simp only [subalgebraBilin_apply] at hJ
        simp [apply_adJ, (horth' ⟨w, hw⟩).1, (horth' ⟨w, hw⟩).2.1, (horth' ⟨w, hw⟩).2.2, hJ])

/-- Linear equivalence between the forward `{n, a3}` Codazzi relations
`X = ρ (ρ Y + 2 T), U = 2 ρ Y + 3 T` and the solved form `\eqref{relations}` (`main.tex:1728`)
when `ρ ≠ 0`. -/
theorem a3_relations_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : ℝ} (hρ : ρ ≠ 0)
    (X Y T U : V) :
    (X = ρ • (ρ • Y + (2 : ℝ) • T) ∧ U = (2 * ρ) • Y + (3 : ℝ) • T) ↔
      (Y = (1 / ρ) • ((2 : ℝ) • U - (3 / ρ) • X) ∧ T = (2 / ρ) • X - U) := by
  have c1 : 1 / ρ * (2 * (2 * ρ)) - 1 / ρ * (3 / ρ * (ρ * ρ)) = 1 := by field_simp; ring
  have c2 : 1 / ρ * (2 * 3) - 1 / ρ * (3 / ρ * (ρ * 2)) = 0 := by field_simp; ring
  have c3 : 2 / ρ * (ρ * ρ) - 2 * ρ = 0 := by field_simp; ring
  have c4 : 2 / ρ * (ρ * 2) - 3 = 1 := by field_simp; ring
  have d1 : ρ * (ρ * (1 / ρ * 2)) + ρ * (2 * (-1)) = 0 := by field_simp; ring
  have d2 : ρ * (2 * (2 / ρ)) - ρ * (ρ * (1 / ρ * (3 / ρ))) = 1 := by field_simp; ring
  have d3 : 2 * ρ * (1 / ρ * 2) - 3 = 1 := by field_simp; ring
  have d4 : 3 * (2 / ρ) - 2 * ρ * (1 / ρ * (3 / ρ)) = 0 := by field_simp; ring
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · calc Y = (1 : ℝ) • Y + (0 : ℝ) • T := by simp
        _ = (1 / ρ * (2 * (2 * ρ)) - 1 / ρ * (3 / ρ * (ρ * ρ))) • Y +
            (1 / ρ * (2 * 3) - 1 / ρ * (3 / ρ * (ρ * 2))) • T := by rw [c1, c2]
        _ = (1 / ρ) • ((2 : ℝ) • ((2 * ρ) • Y + (3 : ℝ) • T) -
            (3 / ρ) • (ρ • (ρ • Y + (2 : ℝ) • T))) := by module
    · calc T = (0 : ℝ) • Y + (1 : ℝ) • T := by simp
        _ = (2 / ρ * (ρ * ρ) - 2 * ρ) • Y + (2 / ρ * (ρ * 2) - 3) • T := by rw [c3, c4]
        _ = (2 / ρ) • (ρ • (ρ • Y + (2 : ℝ) • T)) - ((2 * ρ) • Y + (3 : ℝ) • T) := by module
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · calc X = (0 : ℝ) • U + (1 : ℝ) • X := by simp
        _ = (ρ * (ρ * (1 / ρ * 2)) + ρ * (2 * (-1))) • U +
            (ρ * (2 * (2 / ρ)) - ρ * (ρ * (1 / ρ * (3 / ρ)))) • X := by rw [d1, d2]
        _ = ρ • (ρ • ((1 / ρ) • ((2 : ℝ) • U - (3 / ρ) • X)) +
            (2 : ℝ) • ((2 / ρ) • X - U)) := by module
    · calc U = (1 : ℝ) • U + (0 : ℝ) • X := by simp
        _ = (2 * ρ * (1 / ρ * 2) - 3) • U +
            (3 * (2 / ρ) - 2 * ρ * (1 / ρ * (3 / ρ))) • X := by rw [d3, d4]
        _ = (2 * ρ) • ((1 / ρ) • ((2 : ℝ) • U - (3 / ρ) • X)) +
            (3 : ℝ) • ((2 / ρ) • X - U) := by module

/-- Proposition at `main.tex:1684-1687`: on a Lorentzian Lie algebra `(L, g)` splitting
orthogonally as `H ⊕ span{e, f₀, eb}` with brackets `\eqref{b3abis}` and relations
`X = ρ (ρ Y + 2 T)`, `U = 2 ρ Y + 3 T` (`ρ ≠ 0`),
`ric(eb, f₀) = (1 / ρ) * (g X X + tr(ad_X^H))`; moreover, when `ric(eb, f₀) = 1`
(in particular when `Ric(eb) = f₀ + a • eb`), `X ≠ 0`. -/
theorem ricciBilin_a3_eb_f {g : LinearMap.BilinForm ℝ L} (hg : IsLorentzianBilin g)
    (H : LieSubalgebra ℝ L) {e f₀ eb : L} {ρ x z : ℝ} {X Y T U : H} {A₀ B₀ C₀ : H →ₗ[ℝ] H}
    (htop : H.toSubmodule ⊔ Submodule.span ℝ {e, f₀, eb} = ⊤)
    (horth : ∀ u : H, g (u : L) e = 0 ∧ g (u : L) f₀ = 0 ∧ g (u : L) eb = 0)
    (hee : g e e = 0) (heb : g eb eb = 0) (hef₀ : g e f₀ = 0) (hebf₀ : g eb f₀ = 0)
    (heeb : g e eb = 1) (hf₀f₀ : g f₀ f₀ = 1)
    (hA₀ : IsGSkewAdjoint (subalgebraBilin g H) A₀)
    (hB₀ : IsGSkewAdjoint (subalgebraBilin g H) B₀)
    (hC₀ : IsGSkewAdjoint (subalgebraBilin g H) C₀)
    (hρ : ρ ≠ 0)
    (hX : X = ρ • (ρ • Y + (2 : ℝ) • T))
    (hU : U = (2 * ρ) • Y + (3 : ℝ) • T)
    (heeb_lie : ⁅e, eb⁆ = x • e)
    (hef_lie : ⁅e, f₀⁆ = 0)
    (hebf_lie : ⁅eb, f₀⁆ = z • e - (1 / 2 * x) • f₀)
    (heu_lie : ∀ u : H, ⁅e, (u : L)⁆ = g (X : L) (u : L) • e + (A₀ u : L))
    (hebu_lie : ∀ u : H, ⁅eb, (u : L)⁆ =
      g (Y : L) (u : L) • e - g (X : L) (u : L) • eb + g (T : L) (u : L) • f₀ + (B₀ u : L))
    (hfu_lie : ∀ u : H, ⁅f₀, (u : L)⁆ = g (U : L) (u : L) • e + (C₀ u : L)) :
    ricciBilin g hg.nondegenerate eb f₀ =
      (1 / ρ) * (g (X : L) (X : L) + LinearMap.trace ℝ H (LieAlgebra.ad ℝ H X : H →ₗ[ℝ] H)) ∧
      (ricciBilin g hg.nondegenerate eb f₀ = 1 → X ≠ 0) := by
  have hT : T = (2 / ρ) • X - U := ((a3_relations_iff hρ X Y T U).mp ⟨hX, hU⟩).2
  have hsymm := hg.symm
  have hnd := hg.nondegenerate
  have hpos := a3_pos hg htop (fun u hu ↦ horth ⟨u, hu⟩) hee heb hef₀ hebf₀ heeb hf₀f₀
  have hEucl := isEuclideanBilin_subalgebraBilin hsymm H hpos
  have hndH := hEucl.nondegenerate
  obtain ⟨bH, hbH⟩ := hEucl.exists_orthonormal_basis
  obtain ⟨htrL, _⟩ := a3_subalgebra_trace hg H htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ bH hbH
  have hebe : g eb e = 1 := (hsymm.eq eb e).trans heeb
  have hf₀e : g f₀ e = 0 := (hsymm.eq f₀ e).trans hef₀
  have horth' : ∀ u : H, g e (u : L) = 0 ∧ g f₀ (u : L) = 0 ∧ g eb (u : L) = 0 := fun u ↦
    ⟨(hsymm.eq e u).trans (horth u).1, (hsymm.eq f₀ u).trans (horth u).2.1,
     (hsymm.eq eb u).trans (horth u).2.2⟩
  obtain ⟨hmean, -, -, -, -, hJ_fe, hJ_ff, hJ_feb, hJ_fu, hJ_ebe, hJ_ebf, -, hJ_ebu, -, -, -, -⟩ :=
    a3_b3abis_adJ_and_mean hg H htop horth hee heb hef₀ hebf₀ heeb hf₀f₀ hA₀ hB₀ hC₀
      heeb_lie hef_lie hebf_lie heu_lie hebu_lie hfu_lie
  have htr1 : LinearMap.trace ℝ L
      ((LieAlgebra.ad ℝ L f₀ : L →ₗ[ℝ] L).comp (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) =
      ∑ i, g (C₀ (B₀ (bH i)) : L) (bH i : L) := by
    rw [htrL]
    have h1 : g ⁅f₀, ⁅eb, e⁆⁆ eb = 0 := by
      rw [lie_comm_neg eb e, heeb_lie, lie_neg, lie_smul, lie_comm_neg f₀ e, hef_lie]; simp
    have h2 : g ⁅f₀, ⁅eb, f₀⁆⁆ f₀ = 0 := by
      rw [hebf_lie, lie_sub, lie_smul, lie_smul, lie_comm_neg f₀ e, hef_lie]; simp
    have h4 : ∀ i, g ⁅f₀, ⁅eb, (bH i : L)⁆⁆ (bH i : L) = g (C₀ (B₀ (bH i)) : L) (bH i : L) := by
      intro i
      rw [hebu_lie (bH i)]
      simp only [lie_add, lie_sub, lie_smul, lie_self, lie_comm_neg f₀ e,
        hef_lie, lie_comm_neg f₀ eb, hebf_lie, hfu_lie (B₀ (bH i)), map_add, map_sub, map_neg,
        map_smul, map_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        (horth' (bH i)).1, (horth' (bH i)).2.1]
      ring
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, h1, h2,
      lie_self, map_zero, LinearMap.zero_apply, add_zero, zero_add, h4]
  have htr2 : LinearMap.trace ℝ L
      ((gAdjoint g hnd (LieAlgebra.ad ℝ L f₀ : L →ₗ[ℝ] L)).comp
        (LieAlgebra.ad ℝ L eb : L →ₗ[ℝ] L)) =
      -g (X : L) (U : L) - ∑ i, g (C₀ (B₀ (bH i)) : L) (bH i : L) := by
    rw [htrL]
    simp only [LinearMap.comp_apply, apply_gAdjoint, LieAlgebra.ad_apply]
    have h1 : g ⁅eb, e⁆ ⁅f₀, eb⁆ = 0 := by
      rw [lie_comm_neg eb e, heeb_lie, lie_comm_neg f₀ eb, hebf_lie]; simp [hee, hef₀]
    have h4 : ∀ i, g ⁅eb, (bH i : L)⁆ ⁅f₀, (bH i : L)⁆ =
        -(g (X : L) (bH i : L) * g (U : L) (bH i : L)) -
          g (C₀ (B₀ (bH i)) : L) (bH i : L) := fun i ↦ by
      rw [hebu_lie (bH i), hfu_lie (bH i)]
      have hsk := (isGSkewAdjoint_iff _ C₀).mp hC₀ (B₀ (bH i)) (bH i)
      simp only [subalgebraBilin_apply] at hsk
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hee, hebe, hf₀e, (horth (B₀ (bH i))).1,
        (horth' (C₀ (bH i))).1, (horth' (C₀ (bH i))).2.1, (horth' (C₀ (bH i))).2.2, hsk]
      ring
    have hsum_XU : ∑ i, g (X : L) (bH i : L) * g (U : L) (bH i : L) = g (X : L) (U : L) := by
      simpa only [subalgebraBilin_apply] using
        sum_onb_mul_eq (gH := subalgebraBilin g H) hEucl.symm bH hbH X U
    simp_rw [h1, lie_self, map_zero, LinearMap.zero_apply, zero_add, h4,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum_XU]
  have htrJ : LinearMap.trace ℝ L ((adJ g hnd f₀).comp (adJ g hnd eb)) =
      -2 * g (X : L) (T : L) := by
    have hskJf := (isGSkewAdjoint_iff g (adJ g hnd f₀)).mp (isGSkewAdjoint_adJ hsymm hnd f₀)
    rw [htrL]
    simp_rw [LinearMap.comp_apply, hskJf]
    rw [hJ_fe, hJ_ff, hJ_feb, hJ_ebe, hJ_ebf]
    have hsum_XT : ∑ i, -g (adJ g hnd eb (bH i : L)) (adJ g hnd f₀ (bH i : L)) =
        -g (X : L) (T : L) := by
      simp_rw [show ∀ i, -g (adJ g hnd eb (bH i : L)) (adJ g hnd f₀ (bH i : L)) =
          -(g (X : L) (bH i : L) * g (T : L) (bH i : L)) from fun i ↦ by
        rw [hJ_ebu (bH i), hJ_fu (bH i)]; simp [hee, hebe, hf₀e], Finset.sum_neg_distrib]
      exact congrArg Neg.neg (by
        simpa only [subalgebraBilin_apply] using
          sum_onb_mul_eq (gH := subalgebraBilin g H) hEucl.symm bH hbH X T)
    simp only [map_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hee, hef₀, (horth X).2.1, (horth' T).1, (horth U).1, hsum_XT]
    ring
  let H₀ := meanCurvVec (subalgebraBilin g H) hndH
  have hmean_term : g ⁅meanCurvVec g hnd, f₀⁆ eb + g ⁅meanCurvVec g hnd, eb⁆ f₀ =
      -LinearMap.trace ℝ H (LieAlgebra.ad ℝ H U : H →ₗ[ℝ] H) -
        LinearMap.trace ℝ H (LieAlgebra.ad ℝ H T : H →ₗ[ℝ] H) := by
    have hmean' : meanCurvVec g hnd = -(3 / 2 * x) • e + (H₀ : L) := hmean
    rw [hmean']
    have hUH₀ : g (U : L) (H₀ : L) = LinearMap.trace ℝ H (LieAlgebra.ad ℝ H U : H →ₗ[ℝ] H) := by
      rw [hsymm.eq (U : L)]
      simpa only [subalgebraBilin_apply] using apply_meanCurvVec (subalgebraBilin g H) hndH U
    have hTH₀ : g (T : L) (H₀ : L) = LinearMap.trace ℝ H (LieAlgebra.ad ℝ H T : H →ₗ[ℝ] H) := by
      rw [hsymm.eq (T : L)]
      simpa only [subalgebraBilin_apply] using apply_meanCurvVec (subalgebraBilin g H) hndH T
    simp only [add_lie, smul_lie, hef_lie, heeb_lie, lie_comm_neg (H₀ : L) f₀,
      lie_comm_neg (H₀ : L) eb, hfu_lie H₀, hebu_lie H₀, map_add, map_sub, map_neg, map_smul,
      map_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, heeb, hef₀, hebf₀, hf₀f₀,
      (horth (C₀ H₀)).2.2, (horth (B₀ H₀)).2.1, hUH₀, hTH₀]
    ring
  have hTU : T + U = (2 / ρ) • X := by rw [hT, sub_add_cancel]
  have hgTU : g (X : L) (T : L) + g (X : L) (U : L) = 2 / ρ * g (X : L) (X : L) := by
    rw [← map_add, ← coe_add_sub H T U, hTU, coe_smul_sub H, map_smul, smul_eq_mul]
  have htrTU : LinearMap.trace ℝ H (LieAlgebra.ad ℝ H T : H →ₗ[ℝ] H) +
      LinearMap.trace ℝ H (LieAlgebra.ad ℝ H U : H →ₗ[ℝ] H) =
      2 / ρ * LinearMap.trace ℝ H (LieAlgebra.ad ℝ H X : H →ₗ[ℝ] H) := by
    rw [← map_add, ← map_add (LieAlgebra.ad ℝ H) T U, hTU, map_smul (LieAlgebra.ad ℝ H),
      map_smul, smul_eq_mul]
  have hric : ricciBilin g hnd eb f₀ =
      (1 / ρ) * (g (X : L) (X : L) + LinearMap.trace ℝ H (LieAlgebra.ad ℝ H X : H →ₗ[ℝ] H)) := by
    rw [ricciBilin_comm hsymm hnd eb f₀, ricciBilin_eq_trace_formula hsymm hnd f₀ eb,
      htr1, htr2, htrJ, hmean_term]
    linear_combination (1 / 2 : ℝ) * hgTU + (1 / 2 : ℝ) * htrTU
  refine ⟨hric, fun h1 hX0 ↦ ?_⟩
  rw [hric, hX0] at h1
  simp at h1

end InitialPropositions

end Papers.arxiv_2402_16381
