module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13025.FreeProduct
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases

/-!
# Cyclic-Flat Free-Product Examples (Example 3.12, Figures 1 and 2)

Formalizes Example 3.12 (`ex:no_loop_coloop`) and Figures 1–2 (`fig:Example1.1`,
`fig:Example1.2`) of Alfarano, Byrne, and Fulcher (*The Free Product of $q$-Matroids*,
`arXiv:2412.13025`), constructing $M$ on $\mathbb{F}_2^5$, $N$ on $\mathbb{F}_2^8$, and
$L = M^*$ on $\mathbb{F}_2^5$, proving the counterexample to the literal printed $Z_4$
of $L$, and verifying the cyclic-flat lattices of $M \square N$ and $L \square M$.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

open Submodule

/-! ### 1. General Constructions: Surjective Pullback and Truncation -/

section Helpers

variable {F E E' : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']

omit [FiniteDimensional F E'] in
private lemma finrank_map_add_finrank_inf_ker (q : E →ₗ[F] E') (W : Submodule F E) :
    Module.finrank F ↥(W.map q) + Module.finrank F ↥(W ⊓ LinearMap.ker q) =
      Module.finrank F W := by
  let f : W →ₗ[F] E' := q.domRestrict W
  have hrange : LinearMap.range f = W.map q := by ext y; simp [f]
  have hker : (LinearMap.ker f).map W.subtype = W ⊓ LinearMap.ker q := by
    ext x; simp only [f, mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, coe_subtype,
      mem_inf, Subtype.exists]
    exact ⟨fun ⟨_, ha, hqa, hax⟩ ↦ hax ▸ ⟨ha, hqa⟩, fun ⟨hxW, hqx⟩ ↦ ⟨x, hxW, hqx, rfl⟩⟩
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F ↥(W ⊓ LinearMap.ker q) :=
    (equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.trans
      (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker_dim] at hdim

private def pullbackSurj (P : QMatroid F E') (q : E →ₗ[F] E') : QMatroid F E where
  rk V := P.rk (V.map q)
  rk_le_finrank V := (P.rk_le_finrank (V.map q)).trans (finrank_map_le q V)
  rk_mono _ _ h := P.rk_mono (map_mono h)
  rk_submodular A B := by
    rw [Submodule.map_sup]
    exact (Nat.add_le_add_left (P.rk_mono (map_inf_le (f := q))) _).trans
      (P.rk_submodular (A.map q) (B.map q))

private lemma pullbackSurj_rk (P : QMatroid F E') (q : E →ₗ[F] E') (V : Submodule F E) :
    (pullbackSurj P q).rk V = P.rk (V.map q) := rfl

private lemma pullbackSurj_isCyclicFlat_iff (P : QMatroid F E') {q : E →ₗ[F] E'}
    (hq : Function.Surjective q) (Z : Submodule F E) :
    (pullbackSurj P q).IsCyclicFlat Z ↔ LinearMap.ker q ≤ Z ∧ P.IsCyclicFlat (Z.map q) := by
  have hsp : ∀ x : E, (F ∙ x).map q = F ∙ q x := fun x ↦ by rw [map_span, Set.image_singleton]
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic, QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic,
    QMatroid.isFlat_def, QMatroid.isFlat_def,
    QMatroid.isCyclic_iff_forall_codim_one, QMatroid.isCyclic_iff_forall_codim_one]
  refine ⟨fun ⟨hf, hc⟩ ↦ ?_, fun ⟨hker, hf, hc⟩ ↦ ?_⟩
  · have hker : LinearMap.ker q ≤ Z := fun x hx ↦ by
      by_contra hxZ
      have hlt := hf x hxZ
      rw [pullbackSurj_rk, pullbackSurj_rk, Submodule.map_sup, hsp, LinearMap.mem_ker.mp hx,
        span_zero_singleton, sup_bot_eq] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hker, fun y hy ↦ ?_, fun U hUZ hUdim ↦ ?_⟩
    · rcases hq y with ⟨x, rfl⟩
      simpa only [pullbackSurj_rk, Submodule.map_sup, hsp] using
        hf x (fun hx ↦ hy (mem_map_of_mem hx))
    · let W : Submodule F E := U.comap q
      have hWmap : W.map q = U := map_comap_eq_of_surjective hq U
      have hkerW : LinearMap.ker q ≤ W := fun x hx ↦ by
        simp only [W, mem_comap, LinearMap.mem_ker.mp hx, zero_mem]
      have hWZ : W ≤ Z := (comap_mono hUZ).trans (by rw [comap_map_eq, sup_eq_left.mpr hker])
      have hdW := finrank_map_add_finrank_inf_ker q W
      have hdZ := finrank_map_add_finrank_inf_ker q Z
      rw [hWmap, inf_eq_right.mpr hkerW] at hdW; rw [inf_eq_right.mpr hker] at hdZ
      simpa only [pullbackSurj_rk, hWmap] using hc W hWZ (by omega)
  · refine ⟨fun x hxZ ↦ ?_, fun W hWZ hWdim ↦ ?_⟩
    · have hqx : q x ∉ Z.map q := fun hm ↦ hxZ <| by
        have hxmem : x ∈ (Z.map q).comap q := hm
        rwa [comap_map_eq, sup_eq_left.mpr hker] at hxmem
      simpa only [pullbackSurj_rk, Submodule.map_sup, hsp] using hf (q x) hqx
    · have hmap_le : W.map q ≤ Z.map q := map_mono hWZ
      have hdW := finrank_map_add_finrank_inf_ker q W
      have hdZ := finrank_map_add_finrank_inf_ker q Z
      rw [inf_eq_right.mpr hker] at hdZ
      have := finrank_mono (inf_le_right : W ⊓ LinearMap.ker q ≤ LinearMap.ker q)
      have := finrank_mono hmap_le
      rcases (by omega : Module.finrank F ↥(W.map q) = Module.finrank F ↥(Z.map q) ∨
          Module.finrank F ↥(W.map q) + 1 = Module.finrank F ↥(Z.map q)) with heq | hcodim
      · rw [pullbackSurj_rk, pullbackSurj_rk, eq_of_le_of_finrank_eq hmap_le heq]
      · exact hc (W.map q) hmap_le hcodim

private def truncate (M : QMatroid F E) (k : ℕ) : QMatroid F E where
  rk V := min (M.rk V) k
  rk_le_finrank V := (min_le_left _ _).trans (M.rk_le_finrank V)
  rk_mono _ _ h := min_le_min_right k (M.rk_mono h)
  rk_submodular A B := by
    have := M.rk_submodular A B
    have := M.rk_mono (le_sup_left : A ≤ A ⊔ B); have := M.rk_mono (le_sup_right : B ≤ A ⊔ B)
    have := M.rk_mono (inf_le_left : A ⊓ B ≤ A); have := M.rk_mono (inf_le_right : A ⊓ B ≤ B)
    omega

private lemma truncate_rk (M : QMatroid F E) (k : ℕ) (V : Submodule F E) :
    (truncate M k).rk V = min (M.rk V) k := rfl

private lemma truncate_isCyclicFlat_iff (M : QMatroid F E) {k : ℕ} (hk : k < M.rank)
    (Z : Submodule F E) :
    (truncate M k).IsCyclicFlat Z ↔ (M.IsCyclicFlat Z ∧ M.rk Z < k) ∨ Z = ⊤ := by
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic, QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic]
  by_cases htop : Z = ⊤
  · subst htop; simp only [or_true, iff_true]
    refine ⟨QMatroid.isFlat_top _, (QMatroid.isCyclic_iff_forall_codim_one _ _).mpr fun W _ hW ↦ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : E, x ∉ W := by
      by_contra hall; push Not at hall; have hWt : W = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
      rw [hWt] at hW; omega
    have hlt : W < W ⊔ F ∙ x := lt_of_le_of_ne le_sup_left fun h ↦
      hx (h ▸ mem_sup_right (mem_span_singleton_self x))
    have := finrank_lt_finrank_of_lt hlt; have hle := finrank_mono (le_top : W ⊔ F ∙ x ≤ ⊤)
    have hsup : W ⊔ F ∙ x = ⊤ := eq_top_of_finrank_eq (by rw [finrank_top] at hW hle; omega)
    have hstep := M.rk_sup_span_singleton_le W x
    rw [hsup, M.rk_top] at hstep; rw [truncate_rk, truncate_rk, M.rk_top]; omega
  · simp only [htop, or_false]
    by_cases hlt : M.rk Z < k
    · simp only [hlt, and_true, QMatroid.isFlat_def, QMatroid.isCyclic_iff_forall_codim_one]
      refine ⟨fun ⟨hf, hc⟩ ↦ ⟨fun x hx ↦ ?_, fun W hWZ hWdim ↦ ?_⟩,
        fun ⟨hf, hc⟩ ↦ ⟨fun x hx ↦ ?_, fun W hWZ hWdim ↦ by
          rw [truncate_rk, truncate_rk, hc W hWZ hWdim]⟩⟩
      · have h1 := hf x hx; have := M.rk_sup_span_singleton_le Z x
        rw [truncate_rk, truncate_rk] at h1; omega
      · have h1 := hc W hWZ hWdim; have := M.rk_mono hWZ
        rw [truncate_rk, truncate_rk] at h1; omega
      · have := hf x hx; have :=
        M.rk_sup_span_singleton_le Z x; rw [truncate_rk, truncate_rk]; omega
    · simp only [hlt, and_false, iff_false]; rintro ⟨hf, _⟩
      obtain ⟨x, hx⟩ : ∃ x : E, x ∉ Z := by
        by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
      have h1 := (QMatroid.isFlat_def _ _).mp hf x hx
      have := M.rk_mono (le_sup_left : Z ≤ Z ⊔ F ∙ x); rw [truncate_rk, truncate_rk] at h1; omega

end Helpers

/-! ### 2. The $q$-Matroid $M$ on $\mathbb{F}_2^5$ -/

section Example312M

/-- The five cyclic flats $F_0, \ldots, F_4$ of $M$ on $\mathbb{F}_2^5$ (`ex:no_loop_coloop`). -/
def ex312F : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  ![span (ZMod 2) {![1, 0, 1, 0, 1]},
    span (ZMod 2) {![1, 0, 0, 0, 1], ![0, 1, 0, 1, 1], ![0, 0, 1, 0, 0]},
    span (ZMod 2) {![1, 0, 0, 1, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 1]},
    span (ZMod 2) {![1, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1]},
    ⊤]

private def ex312q : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 0 + x 4, x 1, x 2 + x 4, x 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private lemma ex312q_surjective : Function.Surjective ex312q := fun y ↦
  ⟨![y 0, y 1, y 2, y 3, 0], by ext i; fin_cases i <;> simp [ex312q]⟩

private lemma ex312q_ker : LinearMap.ker ex312q = ex312F 0 := by
  ext x; change ex312q x = 0 ↔ x ∈ span (ZMod 2) {![1, 0, 1, 0, 1]}; rw [mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ by
    rw [← ha]; ext i; fin_cases i <;> simp [ex312q, CharTwo.add_self_eq_zero]⟩
  have h04 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have h0 := h04 _ _ (congrFun hx 0); have h1 : x 1 = 0 := congrFun hx 1
  have h2 := h04 _ _ (congrFun hx 2); have h3 : x 3 = 0 := congrFun hx 3
  exact ⟨x 4, by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩

private def ex312Phi1 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := ![v 0 + v 1, v 0 + v 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private def ex312Phi2 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := ![v 2, v 0 + v 1 + v 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_assoc]; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]

private def ex312Phi3 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := ![v 3, v 0 + v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]

private abbrev ex312U1 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker ex312Phi1
private abbrev ex312U2 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker ex312Phi2
private abbrev ex312U3 : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker ex312Phi3

private lemma finrank_ker_fin4_of_surj (φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
    (hφ : Function.Surjective φ) : Module.finrank (ZMod 2) (LinearMap.ker φ) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h; omega

private def ex312Spread : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {ex312U1, ex312U2, ex312U3}

private lemma ex312Spread_isPartialSpread : QMatroid.IsPartialSpread 2 ex312Spread := by
  have hd1 := finrank_ker_fin4_of_surj ex312Phi1 fun y ↦
    ⟨![0, y 0, 0, y 1], by ext i; fin_cases i <;> simp [ex312Phi1]⟩
  have hd2 := finrank_ker_fin4_of_surj ex312Phi2 fun y ↦
    ⟨![0, 0, y 0, y 1], by ext i; fin_cases i <;> simp [ex312Phi2]⟩
  have hd3 := finrank_ker_fin4_of_surj ex312Phi3 fun y ↦
    ⟨![0, 0, y 1, y 0], by ext i; fin_cases i <;> simp [ex312Phi3]⟩
  have h12 : ex312U1 ⊓ ex312U2 = ⊥ := eq_bot_iff.mpr fun v ⟨h1, h2⟩ ↦ by
    have ⟨r0, r1, r2, r3⟩ := (by decide : ∀ a b c d : ZMod 2, a + b = 0 → a + d = 0 → c = 0 →
      a + b + d = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (v 0) (v 1) (v 2) (v 3)
      (congrFun h1 0) (congrFun h1 1) (congrFun h2 0) (congrFun h2 1)
    ext i; fin_cases i <;> simp [r0, r1, r2, r3]
  have h13 : ex312U1 ⊓ ex312U3 = ⊥ := eq_bot_iff.mpr fun v ⟨h1, h3⟩ ↦ by
    have ⟨r0, r1, r2, r3⟩ := (by decide : ∀ a b c d : ZMod 2, a + b = 0 → a + d = 0 → d = 0 →
      a + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (v 0) (v 1) (v 2) (v 3)
      (congrFun h1 0) (congrFun h1 1) (congrFun h3 0) (congrFun h3 1)
    ext i; fin_cases i <;> simp [r0, r1, r2, r3]
  have h23 : ex312U2 ⊓ ex312U3 = ⊥ := eq_bot_iff.mpr fun v ⟨h2, h3⟩ ↦ by
    have ⟨r0, r1, r2, r3⟩ := (by decide : ∀ a b c d : ZMod 2, c = 0 → a + b + d = 0 → d = 0 →
      a + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (v 0) (v 1) (v 2) (v 3)
      (congrFun h2 0) (congrFun h2 1) (congrFun h3 0) (congrFun h3 1)
    ext i; fin_cases i <;> simp [r0, r1, r2, r3]
  rw [QMatroid.isPartialSpread_iff]
  refine ⟨by rintro V (rfl | rfl | rfl); exacts [hd1, hd2, hd3], ?_⟩
  rintro V (rfl | rfl | rfl) W (rfl | rfl | rfl) hne <;>
    first | exact absurd rfl hne | exact h12 | exact h13 | exact h23
          | (rw [inf_comm]; first | exact h12 | exact h13 | exact h23)

private lemma comb3_mem_span {v₁ v₂ v₃ : Fin 5 → ZMod 2} (a b c : ZMod 2) :
    a • v₁ + b • v₂ + c • v₃ ∈ span (ZMod 2) {v₁, v₂, v₃} :=
  add_mem (add_mem (smul_mem _ _ (subset_span (by simp)))
    (smul_mem _ _ (subset_span (by simp)))) (smul_mem _ _ (subset_span (by simp)))

private lemma ex312F1_eq_comap : ex312F 1 = ex312U1.comap ex312q := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · change span (ZMod 2) {![1, 0, 0, 0, 1], ![0, 1, 0, 1, 1], ![0, 0, 1, 0, 0]} ≤ _
    rw [span_le]; rintro v (rfl | rfl | rfl) <;> exact funext fun i ↦ by fin_cases i <;> decide
  · have ⟨h3, h4⟩ := (by decide : ∀ a b d e : ZMod 2, a + e + b = 0 → a + e + d = 0 →
      d = b ∧ e = a + b) (x 0) (x 1) (x 3) (x 4) (congrFun hx 0) (congrFun hx 1)
    have hxEq : x = x 0 • (![1, 0, 0, 0, 1] : Fin 5 → ZMod 2) +
        x 1 • (![0, 1, 0, 1, 1] : Fin 5 → ZMod 2) + x 2 • (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2) := by
      ext i; fin_cases i <;> simp [h3, h4]
    rw [hxEq]; exact comb3_mem_span (x 0) (x 1) (x 2)

private lemma ex312F2_eq_comap : ex312F 2 = ex312U2.comap ex312q := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · change span (ZMod 2) {![1, 0, 0, 1, 0], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 1]} ≤ _
    rw [span_le]; rintro v (rfl | rfl | rfl) <;> exact funext fun i ↦ by fin_cases i <;> decide
  · have ⟨h4, h3⟩ := (by decide : ∀ a b c d e : ZMod 2, c + e = 0 → a + e + b + d = 0 →
      e = c ∧ d = a + b + c) (x 0) (x 1) (x 2) (x 3) (x 4) (congrFun hx 0) (congrFun hx 1)
    have hxEq : x = x 0 • (![1, 0, 0, 1, 0] : Fin 5 → ZMod 2) +
        x 1 • (![0, 1, 0, 1, 0] : Fin 5 → ZMod 2) + x 2 • (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) := by
      ext i; fin_cases i <;> simp [h3, h4]
    rw [hxEq]; exact comb3_mem_span (x 0) (x 1) (x 2)

private lemma ex312F3_eq_comap : ex312F 3 = ex312U3.comap ex312q := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · change span (ZMod 2) {![1, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1]} ≤ _
    rw [span_le]; rintro v (rfl | rfl | rfl) <;> exact funext fun i ↦ by fin_cases i <;> decide
  · have ⟨h3, h2⟩ := (by decide : ∀ a c d e : ZMod 2, d = 0 → (a + e) + (c + e) = 0 →
      d = 0 ∧ c = a) (x 0) (x 2) (x 3) (x 4) (congrFun hx 0) (congrFun hx 1)
    have hxEq : x = x 0 • (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) +
        x 1 • (![0, 1, 0, 0, 0] : Fin 5 → ZMod 2) + x 4 • (![0, 0, 0, 0, 1] : Fin 5 → ZMod 2) := by
      ext i; fin_cases i <;> simp [h2, h3]
    rw [hxEq]; exact comb3_mem_span (x 0) (x 1) (x 4)

private def ex312P : QMatroid (ZMod 2) (Fin 4 → ZMod 2) :=
  QMatroid.ofPartialTwoSpread (by rw [Module.finrank_fin_fun]) ex312Spread_isPartialSpread

/-- The $q$-matroid $M$ on $\mathbb{F}_2^5$ from Example 3.12 (`ex:no_loop_coloop`). -/
def ex312M : QMatroid (ZMod 2) (Fin 5 → ZMod 2) := pullbackSurj ex312P ex312q

private lemma map_ker_ex312q : (LinearMap.ker ex312q).map ex312q = ⊥ := by
  ext y; simp only [mem_map, LinearMap.mem_ker, mem_bot]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2.symm.trans h1, fun h ↦ ⟨0, map_zero _, h ▸ map_zero _⟩⟩

/-- The cyclic flats of $M$ are precisely $\{F_0, F_1, F_2, F_3, F_4\}$. -/
theorem ex312M_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    ex312M.IsCyclicFlat Z ↔ ∃ i : Fin 5, Z = ex312F i := by
  rw [ex312M, pullbackSurj_isCyclicFlat_iff ex312P ex312q_surjective, ex312P,
    QMatroid.ofPartialTwoSpread_isCyclicFlat_iff]
  constructor
  · rintro ⟨hker, hmap⟩
    have hZ : Z = (Z.map ex312q).comap ex312q := by rw [comap_map_eq, sup_eq_left.mpr hker]
    rcases hmap with hbot | htop | hU1 | hU2 | hU3
    · exact ⟨0, by rw [hZ, hbot, comap_bot, ex312q_ker]⟩
    · exact ⟨4, by rw [hZ, htop, comap_top]; rfl⟩
    · exact ⟨1, by rw [hZ, hU1, ex312F1_eq_comap]⟩
    · exact ⟨2, by rw [hZ, hU2, ex312F2_eq_comap]⟩
    · exact ⟨3, by rw [hZ, hU3, ex312F3_eq_comap]⟩
  · rintro ⟨i, rfl⟩
    match i with
    | 0 => exact ⟨ex312q_ker.le, Or.inl (by rw [← ex312q_ker, map_ker_ex312q])⟩
    | 1 => rw [ex312F1_eq_comap, map_comap_eq_of_surjective ex312q_surjective]
           exact ⟨fun _ hx ↦ by simp [LinearMap.mem_ker.mp hx], Or.inr (Or.inr (Or.inl rfl))⟩
    | 2 => rw [ex312F2_eq_comap, map_comap_eq_of_surjective ex312q_surjective]
           exact ⟨fun _ hx ↦ by simp [LinearMap.mem_ker.mp hx],
             Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 3 => rw [ex312F3_eq_comap, map_comap_eq_of_surjective ex312q_surjective]
           exact ⟨fun _ hx ↦ by simp [LinearMap.mem_ker.mp hx],
             Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    | 4 => refine ⟨le_top, Or.inr (Or.inl ?_)⟩
           change (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).map ex312q = ⊤
           rw [Submodule.map_top, LinearMap.range_eq_top.mpr ex312q_surjective]

/-- The ranks of $M$ on its cyclic flats $F_0, \ldots, F_4$ are $0, 1, 1, 1, 2$. -/
theorem ex312M_rk_ex312F : ∀ i : Fin 5, ex312M.rk (ex312F i) = ![0, 1, 1, 1, 2] i
  | 0 => by
    change ex312P.rk ((ex312F 0).map ex312q) = 0; rw [← ex312q_ker, map_ker_ex312q, QMatroid.rk_bot]
  | 1 => by
    change ex312P.rk ((ex312F 1).map ex312q) = 1
    rw [ex312F1_eq_comap, map_comap_eq_of_surjective ex312q_surjective, ex312P,
      QMatroid.ofPartialTwoSpread_rk_of_mem _ _ (Or.inl rfl)]
  | 2 => by
    change ex312P.rk ((ex312F 2).map ex312q) = 1
    rw [ex312F2_eq_comap, map_comap_eq_of_surjective ex312q_surjective, ex312P,
      QMatroid.ofPartialTwoSpread_rk_of_mem _ _ (Or.inr (Or.inl rfl))]
  | 3 => by
    change ex312P.rk ((ex312F 3).map ex312q) = 1
    rw [ex312F3_eq_comap, map_comap_eq_of_surjective ex312q_surjective, ex312P,
      QMatroid.ofPartialTwoSpread_rk_of_mem _ _ (Or.inr (Or.inr rfl))]
  | 4 => by
    change ex312P.rk ((⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).map ex312q) = 2
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr ex312q_surjective, ← QMatroid.rank_def,
      ex312P, QMatroid.ofPartialTwoSpread_rank]

/-- $M$ has no coloops. -/
theorem ex312M_isColoopless : IsColoopless ex312M :=
  (isColoopless_iff_isCyclicFlat_top ex312M).mpr ((ex312M_isCyclicFlat_iff ⊤).mpr ⟨4, rfl⟩)

/-- $M$ has a loop (namely $F_0 = \langle e_1 + e_3 + e_5 \rangle$), so $M$ is not loopless. -/
theorem ex312M_not_isLoopless : ¬ IsLoopless ex312M := by
  rw [isLoopless_iff_isCyclicFlat_bot, ex312M_isCyclicFlat_iff]
  rintro ⟨i, hi⟩
  have hker : (![1, 0, 1, 0, 1] : Fin 5 → ZMod 2) ∈ LinearMap.ker ex312q := by
    rw [ex312q_ker]; exact subset_span rfl
  have hle : LinearMap.ker ex312q ≤ ex312F i :=
    ((pullbackSurj_isCyclicFlat_iff ex312P ex312q_surjective (ex312F i)).mp
      ((ex312M_isCyclicFlat_iff (ex312F i)).mpr ⟨i, rfl⟩)).1
  have hm : (![1, 0, 1, 0, 1] : Fin 5 → ZMod 2) ∈ (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    hi ▸ hle hker
  simp at hm

end Example312M

/-! ### 3. The $q$-Matroid $N$ on $\mathbb{F}_2^8$ -/

section Example312N

/-- The five cyclic flats $G_0, \ldots, G_4$ of $N$ on $\mathbb{F}_2^8$ (`ex:no_loop_coloop`). -/
def ex312G : Fin 5 → Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  ![⊥,
    span (ZMod 2) {Pi.single 0 1, Pi.single 1 1},
    span (ZMod 2) {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1},
    span (ZMod 2) {Pi.single 4 1, Pi.single 5 1, Pi.single 6 1, Pi.single 7 1},
    ⊤]

private abbrev E8Split := ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) × (Fin 4 → ZMod 2)

private def ex312e8 : E8Split ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun p := ![p.1.1 0, p.1.1 1, p.1.2 0, p.1.2 1, p.2 0, p.2 1, p.2 2, p.2 3]
  invFun v := ((![v 0, v 1], ![v 2, v 3]), ![v 4, v 5, v 6, v 7])
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := Prod.ext
    (Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))
    (by ext i; fin_cases i <;> rfl)
  right_inv _ := by ext i; fin_cases i <;> rfl

private def ex312N1 : QMatroid (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
  freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
    (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)

private def ex312N2 : QMatroid (ZMod 2) (Fin 4 → ZMod 2) :=
  QMatroid.uniform (ZMod 2) (Fin 4 → ZMod 2) 3

private def ex312NPre : QMatroid (ZMod 2) E8Split := ex312N1.directSum ex312N2

/-- The $q$-matroid $N$ on $\mathbb{F}_2^8$ from Example 3.12 (`ex:no_loop_coloop`). -/
def ex312N : QMatroid (ZMod 2) (Fin 8 → ZMod 2) := (truncate ex312NPre 4).mapEquiv ex312e8

private lemma ex312N1_isCyclicFlat_iff
    (Z : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) :
    ex312N1.IsCyclicFlat Z ↔
      Z = ⊥ ∨ Z = (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥ ∨ Z = ⊤ := by
  let U := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
  have hU : ∀ W, U.IsCyclicFlat W ↔ W = ⊥ ∨ W = ⊤ :=
    QMatroid.uniform_isCyclicFlat_iff 1 (by decide) (by rw [Module.finrank_fin_fun]; decide)
  have hcol : IsColoopless U := (isColoopless_iff_isCyclicFlat_top U).mpr ((hU ⊤).mpr (Or.inr rfl))
  have hloo : IsLoopless U := (isLoopless_iff_isCyclicFlat_bot U).mpr ((hU ⊥).mpr (Or.inl rfl))
  have hne : (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≠ ⊤ := fun h ↦ by
    have := congrArg (fun S : Submodule (ZMod 2) (Fin 2 → ZMod 2) ↦ Module.finrank (ZMod 2) S) h
    rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at this; omega
  have hbot : (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod
      (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) = ⊥ := by ext ⟨x, y⟩; simp
  rw [ex312N1, freeProduct_isCyclicFlat_iff_of_coloopless_loopless U U hcol hloo,
    mem_freeProductCyclicFlatsExtended_iff, mem_freeProductCyclicFlatsBase_iff]
  refine ⟨?_, ?_⟩
  · rintro ((⟨Z₁, hZ₁, h1, rfl⟩ | ⟨Z₂, hZ₂, h2, rfl⟩) | rfl)
    · rcases (hU Z₁).mp hZ₁ with rfl | rfl; exacts [Or.inl hbot, absurd rfl h1]
    · rcases (hU Z₂).mp hZ₂ with rfl | rfl; exacts [absurd rfl h2, Or.inr (Or.inr prod_top)]
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl ⟨⊥, (hU ⊥).mpr (Or.inl rfl), hne, hbot.symm⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨⊤, (hU ⊤).mpr (Or.inr rfl), hne.symm, prod_top.symm⟩)

private lemma ex312N1_rk_cases :
    ex312N1.rk ⊥ = 0 ∧
      ex312N1.rk ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) = 1 ∧
      ex312N1.rk ⊤ = 2 := by
  refine ⟨QMatroid.rk_bot _, ?_, ?_⟩
  · rw [ex312N1, freeProduct_rk_prod_bot, QMatroid.uniform_rk_apply, finrank_top,
      Module.finrank_fin_fun]; decide
  · rw [← QMatroid.rank_def, ex312N1, freeProduct_rank, QMatroid.uniform_rank,
      Module.finrank_fin_fun]; decide

private lemma ex312N2_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    ex312N2.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤ :=
  QMatroid.uniform_isCyclicFlat_iff 3 (by decide) (by rw [Module.finrank_fin_fun]; decide) Z

private lemma ex312N2_rk_top : ex312N2.rk ⊤ = 3 := by
  rw [ex312N2, QMatroid.uniform_rk_apply, finrank_top, Module.finrank_fin_fun]; decide

private lemma ex312NPre_rank : ex312NPre.rank = 5 := by
  rw [ex312NPre, QMatroid.directSum_rank, QMatroid.rank_def, QMatroid.rank_def,
    ex312N1_rk_cases.2.2, ex312N2_rk_top]

private lemma mem_span_piSingle_iff (S : Finset (Fin 8)) (v : Fin 8 → ZMod 2) :
    v ∈ span (ZMod 2) ((fun i : Fin 8 ↦ Pi.single i (1 : ZMod 2)) '' (S : Set (Fin 8))) ↔
      ∀ i : Fin 8, i ∉ S → v i = 0 := by
  constructor
  · intro hv
    refine span_induction (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      (fun _ _ _ _ hx hy i hi ↦ by simp [hx i hi, hy i hi])
      (fun _ _ _ hx i hi ↦ by simp [hx i hi]) hv
    rcases hx with ⟨j, hj, rfl⟩
    exact fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hi hj) 1
  · intro hv
    have hvEq : v = ∑ i ∈ S, v i • Pi.single i (1 : ZMod 2) := by
      ext k; rw [Finset.sum_apply]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
          (fun h ↦ absurd hk h)]; simp
      · rw [Finset.sum_eq_zero fun j hj ↦ by
            rw [Pi.smul_apply, Pi.single_eq_of_ne (by rintro rfl; exact hk hj), smul_zero],
          hv k hk]
    rw [hvEq]; exact Submodule.sum_mem _ fun i hi ↦ smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)

private lemma map_ex312e8_G0 :
    ((⊥ : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).prod
      (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).map ex312e8.toLinearMap = ex312G 0 := by
  ext v; simp [ex312G]

private lemma map_ex312e8_G1 :
    (((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥).prod
      (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).map ex312e8.toLinearMap = ex312G 1 := by
  have hS : ex312G 1 = span (ZMod 2)
      ((fun i : Fin 8 ↦ Pi.single i (1 : ZMod 2)) '' (({0, 1} : Finset (Fin 8)) : Set (Fin 8))) :=
    congrArg (span (ZMod 2)) (by ext x; simp)
  rw [hS]; ext v; rw [mem_span_piSingle_iff]
  simp only [mem_map, mem_prod, mem_top, mem_bot, true_and, LinearEquiv.coe_coe]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨hb, hc⟩, h⟩ i hi ↦ by
      dsimp only at hb hc; subst hb hc h; fin_cases i <;> simp_all [ex312e8],
    fun hv ↦ ⟨((![v 0, v 1], 0), 0), ⟨rfl, rfl⟩, by ext i; fin_cases i <;> simp [ex312e8, hv]⟩⟩

private lemma map_ex312e8_G2 :
    ((⊤ : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).prod
      (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).map ex312e8.toLinearMap = ex312G 2 := by
  have hS : ex312G 2 = span (ZMod 2)
      ((fun i : Fin 8 ↦ Pi.single i (1 : ZMod 2)) ''
        (({0, 1, 2, 3} : Finset (Fin 8)) : Set (Fin 8))) :=
    congrArg (span (ZMod 2)) (by ext x; simp)
  rw [hS]; ext v; rw [mem_span_piSingle_iff]
  simp only [mem_map, mem_prod, mem_top, mem_bot, true_and, LinearEquiv.coe_coe]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, hc, h⟩ i hi ↦ by
      dsimp only at hc; subst hc h; fin_cases i <;> simp_all [ex312e8],
    fun hv ↦ ⟨((![v 0, v 1], ![v 2, v 3]), 0), rfl, by ext i; fin_cases i <;> simp [ex312e8, hv]⟩⟩

private lemma map_ex312e8_G3 :
    ((⊥ : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).prod
      (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).map ex312e8.toLinearMap = ex312G 3 := by
  have hS : ex312G 3 = span (ZMod 2)
      ((fun i : Fin 8 ↦ Pi.single i (1 : ZMod 2)) ''
        (({4, 5, 6, 7} : Finset (Fin 8)) : Set (Fin 8))) :=
    congrArg (span (ZMod 2)) (by ext x; simp)
  rw [hS]; ext v; rw [mem_span_piSingle_iff]
  simp only [mem_map, mem_prod, mem_top, mem_bot, and_true, LinearEquiv.coe_coe]
  exact ⟨fun ⟨⟨p, c⟩, hp, h⟩ i hi ↦ by
      dsimp only at hp; subst hp h; fin_cases i <;> simp_all [ex312e8],
    fun hv ↦ ⟨(0, ![v 4, v 5, v 6, v 7]), rfl, by ext i; fin_cases i <;> simp [ex312e8, hv]⟩⟩

private lemma map_ex312e8_G4 :
    (⊤ : Submodule (ZMod 2) E8Split).map ex312e8.toLinearMap = ex312G 4 := by
  rw [Submodule.map_top, LinearEquiv.range]; rfl

/-- The cyclic flats of $N$ are precisely $\{G_0, G_1, G_2, G_3, G_4\}$. -/
theorem ex312N_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    ex312N.IsCyclicFlat Z ↔ ∃ i : Fin 5, Z = ex312G i := by
  have hEq : Z = (Z.map ex312e8.symm.toLinearMap).map ex312e8.toLinearMap := by
    rw [← map_comp]; simp
  have hiff : ex312N.IsCyclicFlat Z ↔
      (truncate ex312NPre 4).IsCyclicFlat (Z.map ex312e8.symm.toLinearMap) := by
    conv_lhs => rw [hEq]
    exact ((truncate ex312NPre 4).mapEquivEquiv ex312e8).map_isCyclicFlat_iff _
  rw [hiff, truncate_isCyclicFlat_iff ex312NPre (by rw [ex312NPre_rank]; decide),
    ex312NPre, QMatroid.directSum_isCyclicFlat_iff]
  constructor
  · rintro (⟨⟨Z₁, Z₂, hZ₁, hZ₂, hZprod⟩, hrk⟩ | htop)
    · rw [hZprod, QMatroid.directSum_rk_prod] at hrk
      have hZ : Z = (Z₁.prod Z₂).map ex312e8.toLinearMap := by rw [hEq, hZprod]
      rcases (ex312N1_isCyclicFlat_iff Z₁).mp hZ₁ with rfl | rfl | rfl <;>
      rcases (ex312N2_isCyclicFlat_iff Z₂).mp hZ₂ with rfl | rfl
      · exact ⟨0, by rw [hZ, map_ex312e8_G0]⟩
      · exact ⟨3, by rw [hZ, map_ex312e8_G3]⟩
      · exact ⟨1, by rw [hZ, map_ex312e8_G1]⟩
      · rw [ex312N1_rk_cases.2.1, ex312N2_rk_top] at hrk; omega
      · exact ⟨2, by rw [hZ, map_ex312e8_G2]⟩
      · rw [ex312N1_rk_cases.2.2, ex312N2_rk_top] at hrk; omega
    · exact ⟨4, by rw [hEq, htop, map_ex312e8_G4]⟩
  · rintro ⟨i, rfl⟩
    have hback : ∀ W : Submodule (ZMod 2) E8Split,
        (W.map ex312e8.toLinearMap).map ex312e8.symm.toLinearMap = W := fun W ↦ by
      rw [← map_comp]; simp
    match i with
    | 0 => rw [← map_ex312e8_G0, hback]
           exact Or.inl ⟨⟨⊥, ⊥, (ex312N1_isCyclicFlat_iff _).mpr (Or.inl rfl),
             (ex312N2_isCyclicFlat_iff _).mpr (Or.inl rfl), rfl⟩, by
             rw [QMatroid.directSum_rk_prod, QMatroid.rk_bot, QMatroid.rk_bot]; decide⟩
    | 1 => rw [← map_ex312e8_G1, hback]
           exact Or.inl ⟨⟨(⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥, ⊥,
             (ex312N1_isCyclicFlat_iff _).mpr (Or.inr (Or.inl rfl)),
             (ex312N2_isCyclicFlat_iff _).mpr (Or.inl rfl), rfl⟩, by
             rw [QMatroid.directSum_rk_prod, ex312N1_rk_cases.2.1, QMatroid.rk_bot]; decide⟩
    | 2 => rw [← map_ex312e8_G2, hback]
           exact Or.inl ⟨⟨⊤, ⊥, (ex312N1_isCyclicFlat_iff _).mpr (Or.inr (Or.inr rfl)),
             (ex312N2_isCyclicFlat_iff _).mpr (Or.inl rfl), rfl⟩, by
             rw [QMatroid.directSum_rk_prod, ex312N1_rk_cases.2.2, QMatroid.rk_bot]; decide⟩
    | 3 => rw [← map_ex312e8_G3, hback]
           exact Or.inl ⟨⟨⊥, ⊤, (ex312N1_isCyclicFlat_iff _).mpr (Or.inl rfl),
             (ex312N2_isCyclicFlat_iff _).mpr (Or.inr rfl), rfl⟩, by
             rw [QMatroid.directSum_rk_prod, QMatroid.rk_bot, ex312N2_rk_top]; decide⟩
    | 4 => rw [← map_ex312e8_G4, hback]; exact Or.inr rfl

/-- The ranks of $N$ on its cyclic flats $G_0, \ldots, G_4$ are $0, 1, 2, 3, 4$. -/
theorem ex312N_rk_ex312G : ∀ i : Fin 5, ex312N.rk (ex312G i) = i.1
  | 0 => by
    rw [← map_ex312e8_G0, ex312N, QMatroid.mapEquiv_rk_map, truncate_rk, ex312NPre,
      QMatroid.directSum_rk_prod, QMatroid.rk_bot, QMatroid.rk_bot]; decide
  | 1 => by
    rw [← map_ex312e8_G1, ex312N, QMatroid.mapEquiv_rk_map, truncate_rk, ex312NPre,
      QMatroid.directSum_rk_prod, ex312N1_rk_cases.2.1, QMatroid.rk_bot]; decide
  | 2 => by
    rw [← map_ex312e8_G2, ex312N, QMatroid.mapEquiv_rk_map, truncate_rk, ex312NPre,
      QMatroid.directSum_rk_prod, ex312N1_rk_cases.2.2, QMatroid.rk_bot]; decide
  | 3 => by
    rw [← map_ex312e8_G3, ex312N, QMatroid.mapEquiv_rk_map, truncate_rk, ex312NPre,
      QMatroid.directSum_rk_prod, QMatroid.rk_bot, ex312N2_rk_top]; decide
  | 4 => by
    rw [← map_ex312e8_G4, ex312N, QMatroid.mapEquiv_rk_map, truncate_rk, ← QMatroid.rank_def,
      ex312NPre_rank]; decide

/-- $N$ has no loops. -/
theorem ex312N_isLoopless : IsLoopless ex312N :=
  (isLoopless_iff_isCyclicFlat_bot ex312N).mpr ((ex312N_isCyclicFlat_iff ⊥).mpr ⟨0, rfl⟩)

end Example312N

/-! ### 4. The $q$-Matroid $L = M^*$ on $\mathbb{F}_2^5$ and Generator Typo in $Z_4$ -/

section Example312L

/-- The five repaired cyclic flats $Z_0, \ldots, Z_4$ of $L$ on $\mathbb{F}_2^5$, with
$Z_4 = F_0^\perp = \langle e_1 + e_5, e_2, e_3 + e_5, e_4 \rangle$. -/
def ex312Z : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  ![⊥,
    span (ZMod 2) {![1, 0, 0, 1, 1], ![0, 1, 0, 1, 0]},
    span (ZMod 2) {![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0]},
    span (ZMod 2) {![0, 0, 1, 0, 1], ![1, 1, 0, 1, 1]},
    span (ZMod 2) {![1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 0]}]

/-- The literal printed generators $\langle e_1 + e_5, e_2, e_3 + e_4, e_4 \rangle$ for $Z_4$ in
`ex:no_loop_coloop`, which contain a typo ($e_3 + e_4$ instead of $e_3 + e_5$). -/
def ex312Z4Literal : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  span (ZMod 2) {![1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 1, 0]}

private lemma ex312Z4Literal_coord_eq {v : Fin 5 → ZMod 2} (hv : v ∈ ex312Z4Literal) :
    v 0 = v 4 := by
  refine span_induction (fun x hx ↦ ?_) rfl
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hv
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- Counterexample to the literal printed $Z_4$: it fails to contain $Z_2$. -/
theorem ex312_literal_Z4_not_contains_Z2 : ¬ (ex312Z 2 ≤ ex312Z4Literal) := fun hle ↦
  one_ne_zero (ex312Z4Literal_coord_eq
    (hle (subset_span (show (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) ∈ _ by simp))))

/-- Counterexample to the literal printed $Z_4$: it fails to contain $Z_3$. -/
theorem ex312_literal_Z4_not_contains_Z3 : ¬ (ex312Z 3 ≤ ex312Z4Literal) := fun hle ↦
  zero_ne_one (ex312Z4Literal_coord_eq
    (hle (subset_span (show (![0, 0, 1, 0, 1] : Fin 5 → ZMod 2) ∈ _ by simp))))

private abbrev ex312B5 : LinearMap.BilinForm (ZMod 2) (Fin 5 → ZMod 2) :=
  QMatroid.stdDotBilinForm (ZMod 2) (Fin 5)

private lemma mem_ex312B5_orthogonal_span {S : Set (Fin 5 → ZMod 2)} {v : Fin 5 → ZMod 2} :
    v ∈ ex312B5.orthogonal (span (ZMod 2) S) ↔
      ∀ g ∈ S, g 0 * v 0 + g 1 * v 1 + g 2 * v 2 + g 3 * v 3 + g 4 * v 4 = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h g hg ↦ by
    simpa [ex312B5, QMatroid.stdDotBilinForm_apply, Fin.sum_univ_five, add_assoc] using
      h g (subset_span hg), fun h x hx ↦ ?_⟩
  refine span_induction (fun g hg ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb]) (fun _ _ _ ha ↦ by simp [map_smul, ha]) hx
  simpa [ex312B5, QMatroid.stdDotBilinForm_apply, Fin.sum_univ_five, add_assoc] using h g hg

private lemma ex312B5_orthogonal_Z :
    ∀ i : Fin 5, ex312B5.orthogonal (ex312Z i) = ex312F (![4, 1, 3, 2, 0] i)
  | 0 => by ext v; simp [ex312Z, ex312F]
  | 1 => by
    change ex312B5.orthogonal (span (ZMod 2) {![1, 0, 0, 1, 1], ![0, 1, 0, 1, 0]}) = ex312F 1
    rw [ex312F1_eq_comap]; ext v; rw [mem_ex312B5_orthogonal_span, mem_comap, LinearMap.mem_ker]
    have h1 : (∀ g ∈ ({![1, 0, 0, 1, 1], ![0, 1, 0, 1, 0]} : Set (Fin 5 → ZMod 2)),
        g 0 * v 0 + g 1 * v 1 + g 2 * v 2 + g 3 * v 3 + g 4 * v 4 = 0) ↔
        v 0 + v 3 + v 4 = 0 ∧ v 1 + v 3 = 0 := by simp [add_assoc]
    have h2 : ex312Phi1 (ex312q v) = 0 ↔ v 0 + v 4 + v 1 = 0 ∧ v 0 + v 4 + v 3 = 0 := by
      simp [funext_iff, Fin.forall_fin_two, ex312Phi1, ex312q]
    rw [h1, h2]
    exact (by decide : ∀ a b d e : ZMod 2,
      (a + d + e = 0 ∧ b + d = 0) ↔ (a + e + b = 0 ∧ a + e + d = 0)) (v 0) (v 1) (v 3) (v 4)
  | 2 => by
    change ex312B5.orthogonal (span (ZMod 2) {![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0]}) = ex312F 3
    rw [ex312F3_eq_comap]; ext v; rw [mem_ex312B5_orthogonal_span, mem_comap, LinearMap.mem_ker]
    have h1 : (∀ g ∈ ({![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0]} : Set (Fin 5 → ZMod 2)),
        g 0 * v 0 + g 1 * v 1 + g 2 * v 2 + g 3 * v 3 + g 4 * v 4 = 0) ↔
        v 0 + v 2 = 0 ∧ v 3 = 0 := by simp
    have h2 : ex312Phi3 (ex312q v) = 0 ↔ v 3 = 0 ∧ (v 0 + v 4) + (v 2 + v 4) = 0 := by
      simp [funext_iff, Fin.forall_fin_two, ex312Phi3, ex312q]
    rw [h1, h2]
    exact (by decide : ∀ a c d e : ZMod 2,
      (a + c = 0 ∧ d = 0) ↔ (d = 0 ∧ (a + e) + (c + e) = 0)) (v 0) (v 2) (v 3) (v 4)
  | 3 => by
    change ex312B5.orthogonal (span (ZMod 2) {![0, 0, 1, 0, 1], ![1, 1, 0, 1, 1]}) = ex312F 2
    rw [ex312F2_eq_comap]; ext v; rw [mem_ex312B5_orthogonal_span, mem_comap, LinearMap.mem_ker]
    have h1 : (∀ g ∈ ({![0, 0, 1, 0, 1], ![1, 1, 0, 1, 1]} : Set (Fin 5 → ZMod 2)),
        g 0 * v 0 + g 1 * v 1 + g 2 * v 2 + g 3 * v 3 + g 4 * v 4 = 0) ↔
        v 2 + v 4 = 0 ∧ v 0 + v 1 + v 3 + v 4 = 0 := by simp [add_assoc]
    have h2 : ex312Phi2 (ex312q v) = 0 ↔ v 2 + v 4 = 0 ∧ v 0 + v 4 + v 1 + v 3 = 0 := by
      simp [funext_iff, Fin.forall_fin_two, ex312Phi2, ex312q]
    rw [h1, h2]
    exact (by decide : ∀ a b c d e : ZMod 2,
      (c + e = 0 ∧ a + b + d + e = 0) ↔ (c + e = 0 ∧ a + e + b + d = 0))
      (v 0) (v 1) (v 2) (v 3) (v 4)
  | 4 => by
    change ex312B5.orthogonal (span (ZMod 2)
      {![1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 0]}) = ex312F 0
    rw [← ex312q_ker]; ext v; rw [mem_ex312B5_orthogonal_span, LinearMap.mem_ker]
    have h1 : (∀ g ∈ ({![1, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 1],
        ![0, 0, 0, 1, 0]} : Set (Fin 5 → ZMod 2)),
        g 0 * v 0 + g 1 * v 1 + g 2 * v 2 + g 3 * v 3 + g 4 * v 4 = 0) ↔
        v 0 + v 4 = 0 ∧ v 1 = 0 ∧ v 2 + v 4 = 0 ∧ v 3 = 0 := by simp [add_assoc]
    have h2 : ex312q v = 0 ↔ v 0 + v 4 = 0 ∧ v 1 = 0 ∧ v 2 + v 4 = 0 ∧ v 3 = 0 := by
      rw [funext_iff]; exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by
        fin_cases j <;> simp [ex312q, h0, h1, h2, h3]⟩
    rw [h1, h2]

/-- The $q$-matroid $L = M^*$ on $\mathbb{F}_2^5$ from Example 3.12 (`ex:no_loop_coloop`). -/
def ex312L : QMatroid (ZMod 2) (Fin 5 → ZMod 2) :=
  ex312M.dual ex312B5 (QMatroid.stdDotBilinForm_nondegenerate (ZMod 2) (Fin 5))
    (QMatroid.stdDotBilinForm_isSymm (ZMod 2) (Fin 5))

/-- The cyclic flats of $L$ are precisely $\{Z_0, Z_1, Z_2, Z_3, Z_4\}$. -/
theorem ex312L_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    ex312L.IsCyclicFlat Z ↔ ∃ i : Fin 5, Z = ex312Z i := by
  have hnd := QMatroid.stdDotBilinForm_nondegenerate (ZMod 2) (Fin 5)
  have hsy := QMatroid.stdDotBilinForm_isSymm (ZMod 2) (Fin 5)
  have hinv : ∀ i : Fin 5, (![4, 1, 3, 2, 0] : Fin 5 → Fin 5) (![4, 1, 3, 2, 0] i) = i := by decide
  rw [ex312L, QMatroid.dual_isCyclicFlat_iff, ex312M_isCyclicFlat_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨![4, 1, 3, 2, 0] i,
      (ex312B5.orthogonal_eq_orthogonal_iff hnd hsy).mp
        (hi.trans (by rw [ex312B5_orthogonal_Z, hinv]))⟩,
    fun ⟨i, hi⟩ ↦ ⟨![4, 1, 3, 2, 0] i, hi ▸ ex312B5_orthogonal_Z i⟩⟩

private lemma finrank_ex312F : ∀ i : Fin 5, Module.finrank (ZMod 2) (ex312F i) = ![1, 3, 3, 3, 5] i
  | 0 => by
    change Module.finrank (ZMod 2) (span (ZMod 2) {![1, 0, 1, 0, 1]}) = 1
    exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))
  | 1 | 2 | 3 => by
    have hker1 : Module.finrank (ZMod 2) (LinearMap.ker ex312q) = 1 := by
      rw [ex312q_ker]; change Module.finrank (ZMod 2) (span (ZMod 2) {![1, 0, 1, 0, 1]}) = 1
      exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))
    have hcomap : ∀ U : Submodule (ZMod 2) (Fin 4 → ZMod 2), U ∈ ex312Spread →
        Module.finrank (ZMod 2) ↥(U.comap ex312q) = 3 := fun U hU ↦ by
      have h := finrank_map_add_finrank_inf_ker ex312q (U.comap ex312q)
      rw [map_comap_eq_of_surjective ex312q_surjective,
        inf_eq_right.mpr (fun _ hx ↦ by simp [LinearMap.mem_ker.mp hx]),
        ex312Spread_isPartialSpread.finrank_eq hU, hker1] at h; exact h.symm
    first
      | (rw [ex312F1_eq_comap]; exact hcomap _ (Or.inl rfl))
      | (rw [ex312F2_eq_comap]; exact hcomap _ (Or.inr (Or.inl rfl)))
      | (rw [ex312F3_eq_comap]; exact hcomap _ (Or.inr (Or.inr rfl)))
  | 4 => by change Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = 5; simp

/-- The ranks of $L$ on its cyclic flats $Z_0, \ldots, Z_4$ are $0, 1, 1, 1, 2$. -/
theorem ex312L_rk_ex312Z (i : Fin 5) : ex312L.rk (ex312Z i) = ![0, 1, 1, 1, 2] i := by
  have hnd := QMatroid.stdDotBilinForm_nondegenerate (ZMod 2) (Fin 5)
  have hM : ex312M.rank = 2 := by rw [QMatroid.rank_def]; exact ex312M_rk_ex312F 4
  have hdim := ex312B5.finrank_orthogonal hnd (ex312Z i)
  rw [Module.finrank_fin_fun, ex312B5_orthogonal_Z, finrank_ex312F] at hdim
  rw [ex312L, QMatroid.dual_rk_apply, hM, ex312B5_orthogonal_Z, ex312M_rk_ex312F]
  fin_cases i
  · change Module.finrank (ZMod 2) (ex312Z 0) + 2 - 2 = 0; simp at hdim; omega
  · change Module.finrank (ZMod 2) (ex312Z 1) + 1 - 2 = 1; simp at hdim; omega
  · change Module.finrank (ZMod 2) (ex312Z 2) + 1 - 2 = 1; simp at hdim; omega
  · change Module.finrank (ZMod 2) (ex312Z 3) + 1 - 2 = 1; simp at hdim; omega
  · change Module.finrank (ZMod 2) (ex312Z 4) + 0 - 2 = 2; simp at hdim; omega

/-- $L$ has no loops. -/
theorem ex312L_isLoopless : IsLoopless ex312L :=
  (isLoopless_iff_isCyclicFlat_bot ex312L).mpr ((ex312L_isCyclicFlat_iff ⊥).mpr ⟨0, rfl⟩)

/-- $L$ has a coloop (namely $Z_4 = F_0^\perp$), so $L$ is not coloopless. -/
theorem ex312L_not_isColoopless : ¬ IsColoopless ex312L := by
  rw [isColoopless_iff_isCyclicFlat_top, ex312L_isCyclicFlat_iff]
  rintro ⟨i, hi⟩
  have hnd := QMatroid.stdDotBilinForm_nondegenerate (ZMod 2) (Fin 5)
  have horth : ex312B5.orthogonal (ex312Z i) = ⊥ := by
    rw [← hi]; ext v
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, mem_top, forall_const, mem_bot]
    exact ⟨fun h ↦ hnd.2 v (fun w ↦ (QMatroid.stdDotBilinForm_isSymm _ _).eq w v ▸ h w),
      fun hv _ ↦ by rw [hv, map_zero]⟩
  have hdim := congrArg (fun S : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦ Module.finrank (ZMod 2) S)
    horth
  rw [ex312B5_orthogonal_Z, finrank_ex312F, finrank_bot] at hdim
  fin_cases i <;> simp at hdim

end Example312L

/-! ### 5. Figures 1 and 2 (`fig:Example1.1` and `fig:Example1.2`) -/

section Figures

/-- Figure 1 pinchpoint identification: $F_4 \oplus 0 = \mathbb{F}_2^5 \oplus G_0$. -/
theorem ex312_M_freeProd_N_pinchpoint :
    (ex312F 4).prod (⊥ : Submodule (ZMod 2) (Fin 8 → ZMod 2)) =
      (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).prod (ex312G 0) := by rfl

/-- Figure 1 (`fig:Example1.1`): the cyclic flats of $M \square N$ are precisely
$\{F_i \oplus 0 : 0 \le i \le 4\} \cup \{\mathbb{F}_2^5 \oplus G_j : 0 \le j \le 4\}$ (with the
pinchpoint identification $F_4 \oplus 0 = \mathbb{F}_2^5 \oplus G_0$, giving 9 cyclic flats). -/
theorem ex312_M_freeProd_N_isCyclicFlat_iff
    (Z : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 8 → ZMod 2))) :
    (freeProduct ex312M ex312N).IsCyclicFlat Z ↔
      (∃ i : Fin 5, Z = (ex312F i).prod ⊥) ∨
      (∃ j : Fin 5, Z = (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).prod (ex312G j)) := by
  rw [freeProduct_isCyclicFlat_iff_of_coloopless_loopless ex312M ex312N
      ex312M_isColoopless ex312N_isLoopless,
    mem_freeProductCyclicFlatsExtended_iff, mem_freeProductCyclicFlatsBase_iff]
  constructor
  · rintro ((⟨Z₁, hZ₁, _, rfl⟩ | ⟨Z₂, hZ₂, _, rfl⟩) | rfl)
    · rcases (ex312M_isCyclicFlat_iff Z₁).mp hZ₁ with ⟨i, rfl⟩; exact Or.inl ⟨i, rfl⟩
    · rcases (ex312N_isCyclicFlat_iff Z₂).mp hZ₂ with ⟨j, rfl⟩; exact Or.inr ⟨j, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · by_cases htop : ex312F i = ⊤
      · exact Or.inr (by rw [htop])
      · exact Or.inl (Or.inl ⟨ex312F i, (ex312M_isCyclicFlat_iff _).mpr ⟨i, rfl⟩, htop, rfl⟩)
    · by_cases hbot : ex312G j = ⊥
      · exact Or.inr (by rw [hbot])
      · exact Or.inl (Or.inr ⟨ex312G j, (ex312N_isCyclicFlat_iff _).mpr ⟨j, rfl⟩, hbot, rfl⟩)

/-- Figure 2 (`fig:Example1.2`): the cyclic flats of $L \square M$ are precisely
$\{Z_i \oplus 0 : 0 \le i \le 4\} \cup \{\mathbb{F}_2^5 \oplus F_j : 0 \le j \le 4\}$ (10 cyclic
flats). -/
theorem ex312_L_freeProd_M_isCyclicFlat_iff
    (Z : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) :
    (freeProduct ex312L ex312M).IsCyclicFlat Z ↔
      (∃ i : Fin 5, Z = (ex312Z i).prod ⊥) ∨
      (∃ j : Fin 5, Z = (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).prod (ex312F j)) := by
  have hnot : ¬ (IsColoopless ex312L ∧ IsLoopless ex312M) := fun h ↦ ex312L_not_isColoopless h.1
  rw [freeProduct_isCyclicFlat_iff_of_not_coloopless_loopless ex312L ex312M hnot,
    mem_freeProductCyclicFlatsBase_iff]
  constructor
  · rintro (⟨Z₁, hZ₁, _, rfl⟩ | ⟨Z₂, hZ₂, _, rfl⟩)
    · rcases (ex312L_isCyclicFlat_iff Z₁).mp hZ₁ with ⟨i, rfl⟩; exact Or.inl ⟨i, rfl⟩
    · rcases (ex312M_isCyclicFlat_iff Z₂).mp hZ₂ with ⟨j, rfl⟩; exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine Or.inl ⟨ex312Z i, (ex312L_isCyclicFlat_iff _).mpr ⟨i, rfl⟩, fun htop ↦ ?_, rfl⟩
      exact ex312L_not_isColoopless ((isColoopless_iff_isCyclicFlat_top ex312L).mpr
        (htop ▸ (ex312L_isCyclicFlat_iff _).mpr ⟨i, rfl⟩))
    · refine Or.inr ⟨ex312F j, (ex312M_isCyclicFlat_iff _).mpr ⟨j, rfl⟩, fun hbot ↦ ?_, rfl⟩
      exact ex312M_not_isLoopless ((isLoopless_iff_isCyclicFlat_bot ex312M).mpr
        (hbot ▸ (ex312M_isCyclicFlat_iff _).mpr ⟨j, rfl⟩))

/-- In Figure 2, $\mathbb{F}_2^5 \oplus 0$ is not a cyclic flat of $L \square M$. -/
theorem ex312_L_freeProd_M_not_isCyclicFlat_top_prod_bot :
    ¬ (freeProduct ex312L ex312M).IsCyclicFlat
      ((⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).prod ⊥) := by
  rw [ex312_L_freeProd_M_isCyclicFlat_iff]
  rintro (⟨i, hi⟩ | ⟨j, hj⟩)
  · have htop : ex312Z i = ⊤ := by
      have := congrArg (map (LinearMap.fst (ZMod 2) (Fin 5 → ZMod 2) (Fin 5 → ZMod 2))) hi
      simpa [prod_map_fst] using this.symm
    exact ex312L_not_isColoopless ((isColoopless_iff_isCyclicFlat_top ex312L).mpr
      (htop ▸ (ex312L_isCyclicFlat_iff _).mpr ⟨i, rfl⟩))
  · have hbot : ex312F j = ⊥ := by
      have := congrArg (map (LinearMap.snd (ZMod 2) (Fin 5 → ZMod 2) (Fin 5 → ZMod 2))) hj
      simpa [prod_map_snd] using this.symm
    exact ex312M_not_isLoopless ((isLoopless_iff_isCyclicFlat_bot ex312M).mpr
      (hbot ▸ (ex312M_isCyclicFlat_iff _).mpr ⟨j, rfl⟩))

/-- The stacking edge in Figure 2: $Z_4 \oplus 0 < \mathbb{F}_2^5 \oplus F_0$. -/
theorem ex312_L_freeProd_M_stacking_lt :
    (ex312Z 4).prod (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2)) <
      (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).prod (ex312F 0) := by
  refine lt_of_le_of_ne (prod_mono le_top bot_le) fun heq ↦ ?_
  have hmem : ((0 : Fin 5 → ZMod 2), (![1, 0, 1, 0, 1] : Fin 5 → ZMod 2)) ∈
      (⊤ : Submodule (ZMod 2) (Fin 5 → ZMod 2)).prod (ex312F 0) :=
    ⟨trivial, subset_span rfl⟩
  rw [← heq] at hmem
  exact one_ne_zero (congrFun (hmem.2 : (![1, 0, 1, 0, 1] : Fin 5 → ZMod 2) = 0) 0)

end Figures

end

end

end Papers.arxiv_2412_13025
