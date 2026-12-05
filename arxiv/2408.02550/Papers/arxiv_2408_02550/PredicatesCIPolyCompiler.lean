module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCISlots
public import Papers.arxiv_2408_02550.TilingReduction

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Polynomial-Time Combinators for the AEIP-to-CI Compiler (`Section 4.7` & `Section 5`)

Proves polynomial-time computability of `hasReachCycle` (`computableInPolyTime_hasReachCycle`) and
of the flat `BoundedCIInst` compiler `compileAEIP` (`computableInPolyTime_compileAEIP_const` and
`computableInPolyTime_compileAEIP_gen`) via `ArrayMachine` combinators.

## Main declarations

- `computableInPolyTime_hasReachCycle`
- `computableInPolyTime_compileAEIP_const`, `computableInPolyTime_compileAEIP_gen`

## Source correspondence

- `ci-conexptime.tex`, Section 4.7 (`Final construction`,
  Theorem `\label{thm:repr}`) and Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability

section PolyCombinators

private abbrev CU {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) : Prop :=
  ComputableInPolyTime ea unaryUnit f
private abbrev CB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) : Prop :=
  ComputableInPolyTime ea encodeBool f

private lemma p_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma p_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma p_const {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma c_bin {α β γ δ αΓ βΓ γΓ δΓ : Type} [Finite βΓ] [Finite γΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {ed : δ → List δΓ} {f : α → β} {g : α → γ}
    {op : β × γ → δ} (h : ComputableInPolyTime (encodeProdList eb ec) ed op)
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g) :
    ComputableInPolyTime ea ed (fun x ↦ op (f x, g x)) := (hf.prodMk hg).comp h
private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CU ea (fun x ↦ f x + g x) := c_bin computableInPolyTime_add_unary hf hg
private lemma p_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CU ea (fun x ↦ f x - g x) := c_bin computableInPolyTime_sub_unary hf hg
private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CU ea (fun x ↦ f x * g x) := c_bin computableInPolyTime_mul_unary hf hg
private lemma p_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CU ea (fun x ↦ f x / g x) := c_bin computableInPolyTime_div_unary hf hg
private lemma p_mod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CU ea (fun x ↦ f x % g x) := c_bin computableInPolyTime_mod_unary hf hg
private lemma p_le {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CB ea (fun x ↦ decide (f x ≤ g x)) := c_bin computableInPolyTime_le_unary hf hg
private lemma p_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CB ea (fun x ↦ decide (f x < g x)) := c_bin computableInPolyTime_lt_unary hf hg
private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CB ea (fun x ↦ decide (f x = g x)) := c_bin computableInPolyTime_eq_unary hf hg
private lemma p_ne {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CB ea (fun x ↦ decide (f x ≠ g x)) := (p_eq hf hg).not.of_eq fun x ↦ by simp
private lemma p_app {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) := c_bin computableInPolyTime_list_append hf hg
private lemma p_rep {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : CU ea fn) (hfb : CB ea fb) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (fn x) (fb x)) :=
  c_bin computableInPolyTime_list_replicate hfn hfb
private lemma p_blkMem {α αΓ : Type} {ea : α → List αΓ} {fb₁ fb₂ fj : α → ℕ}
    (h1 : CU ea fb₁) (h2 : CU ea fb₂) (hj : CU ea fj) :
    CB ea (fun x ↦ blkMem (fb₁ x, fb₂ x) (fj x)) :=
  ((p_le h1 hj).and (p_lt hj (p_add h1 h2))).of_eq fun _ ↦ (Bool.decide_and _ _).symm
private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ} (hg : ComputableInPolyTime ea id g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end PolyCombinators

section GadgetPolyTime

private lemma p_triplePredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {a1 b1 a2 b2 a3 b3 ft fs fj : γ → ℕ} (ha1 : CU ea a1) (hb1 : CU ea b1) (ha2 : CU ea a2)
    (hb2 : CU ea b2) (ha3 : CU ea a3) (hb3 : CU ea b3) (hft : CU ea ft) (hfs : CU ea fs)
    (hfj : CU ea fj) :
    CB ea (fun x ↦ triplePredHas (a1 x, b1 x) (a2 x, b2 x) (a3 x, b3 x)
      (ft x) (fs x) (fj x)) := by
  let pc := p_const (ea := ea) (eb := unaryUnit); let bF := p_const (ea := ea) (eb :=
    encodeBool) false
  have m1 := p_blkMem ha1 hb1 hfj; have m2 := p_blkMem ha2 hb2 hfj; have m3 := p_blkMem ha3 hb3 hfj
  have s0 := p_eq hfs (pc 0); have s1 := p_eq hfs (pc 1); have s2 := p_lt hfs (pc 2)
  exact ((p_eq hft (pc 0)).ite (s2.ite m1 (m2.or m3)) ((p_eq hft (pc 1)).ite (s2.ite m2 (m1.or m3))
    ((p_eq hft (pc 2)).ite (s2.ite m3 (m1.or m2)) ((p_eq hft (pc 3)).ite (s0.ite m1 (s1.ite m2 bF))
    ((p_eq hft (pc 4)).ite (s0.ite m1 (s1.ite m3 bF)) (s0.ite m2 (s1.ite m3 bF))))))).of_eq
    fun _ ↦ by rw [triplePredHas_def]; simp only [decide_eq_true_eq]

private lemma p_unifPredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (bound : ℕ) {fY1 fY2 foff ft fs fj : γ → ℕ} (h1 : CU ea fY1)
    (h2 : CU ea fY2) (ho : CU ea foff) (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ unifPredHas isConst bound (fY1 x, fY2 x) (foff x) (ft x) (fs x) (fj x)) :=
  have hw := p_const (ea := ea) (eb := unaryUnit) (constWidth isConst bound)
  (p_triplePredHas h1 h2 ho hw (p_add ho hw) hw ht hs hj).of_eq fun _ ↦ rfl

private lemma p_unifEqPredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (boundY : ℕ) {fY1 fY2 fZ1 fZ2 foff ft fs fj : γ → ℕ} (hY1 : CU ea fY1)
    (hY2 : CU ea fY2) (hZ1 : CU ea fZ1) (hZ2 : CU ea fZ2) (ho : CU ea foff) (ht : CU ea ft)
    (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ unifEqPredHas isConst boundY (fY1 x, fY2 x) (fZ1 x, fZ2 x)
      (foff x) (ft x) (fs x) (fj x)) :=
  let pc := p_const (ea := ea) (eb := unaryUnit)
  have hw := pc (constWidth isConst boundY); have h2w := pc (2 * constWidth isConst boundY)
  ((p_lt ht (pc 6)).ite (p_triplePredHas hY1 hY2 ho hw (p_add ho hw) hw ht hs hj)
    (p_triplePredHas hZ1 hZ2 ho hw (p_add ho h2w) hw (p_sub ht (pc 6)) hs hj)).of_eq
    fun _ ↦ by rw [unifEqPredHas_def]; simp only [decide_eq_true_eq]

private lemma p_powPredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (l bY bG : ℕ) {fY1 fY2 fG1 fG2 foff ft fs fj : γ → ℕ} (hY1 : CU ea fY1)
    (hY2 : CU ea fY2) (hG1 : CU ea fG1) (hG2 : CU ea fG2) (ho : CU ea foff) (ht : CU ea ft)
    (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ powPredHas isConst l bY bG (fY1 x, fY2 x) (fG1 x, fG2 x)
      (foff x) (ft x) (fs x) (fj x)) := by
  let wY := constWidth isConst bY; let wG := constWidth isConst bG
  let pc := p_const (ea := ea) (eb := unaryUnit); let bF := p_const (ea := ea) (eb :=
    encodeBool) false
  have hwY := pc wY; have hlY := pc (l * wY); have hwG := pc wG; have hU1 := p_add ho hlY
  have hoGU := p_add hU1 hwG; have hmU := p_blkMem hU1 hwG hj; have hmZa := p_blkMem ho hlY hj
  have hq := p_div (p_sub ht (pc 14)) (pc 13); have hr := p_mod (p_sub ht (pc 14)) (pc 13)
  have hZq1 := p_add ho (p_mul hq hwY); have s2 := p_lt hs (pc 2)
  exact ((p_lt ht (pc 12)).ite (p_unifEqPredHas isConst bG hG1 hG2 hU1 hwG hoGU ht hs hj)
    ((p_eq ht (pc 12)).ite (s2.ite hmU hmZa) ((p_eq ht (pc 13)).ite (s2.ite hmZa hmU)
    ((p_lt hr (pc 12)).ite (p_unifEqPredHas isConst bY hY1 hY2 hZq1 hwY
      (p_add (p_add hoGU (pc (3 * wG))) (p_mul hq (pc (3 * wY)))) hr hs hj)
    ((p_eq hs (pc 0)).ite (p_blkMem hZq1 hwY hj)
      ((p_eq hs (pc 1)).ite (p_blkMem ho (p_mul hq hwY) hj) bF)))))).of_eq
    fun _ ↦ by rw [powPredHas_def]; dsimp only [wY, wG]; simp only [decide_eq_true_eq]

private lemma p_prod2PredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (b₀ b₁ bG : ℕ) {f01 f02 f11 f12 fG1 fG2 foff ft fs fj : γ → ℕ}
    (h01 : CU ea f01) (h02 : CU ea f02) (h11 : CU ea f11) (h12 : CU ea f12) (hG1 : CU ea fG1)
    (hG2 : CU ea fG2) (ho : CU ea foff) (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ prod2PredHas isConst b₀ b₁ bG (f01 x, f02 x) (f11 x, f12 x) (fG1 x, fG2 x)
      (foff x) (ft x) (fs x) (fj x)) := by
  let w₀ := constWidth isConst b₀; let w₁ := constWidth isConst b₁
  let wG := constWidth isConst bG; let pc := p_const (ea := ea) (eb := unaryUnit)
  let bF := p_const (ea := ea) (eb := encodeBool) false
  have hw₀ := pc w₀; have hw₁ := pc w₁; have hwG := pc wG; have hZ1 := p_add ho hw₀
  have hUs := p_add hZ1 hw₁; have hoGU := p_add hUs hwG; have ho0 := p_add hoGU (pc (3 * wG))
  have hmU := p_blkMem hUs hwG hj; have hmZa := p_blkMem ho (pc (w₀ + w₁)) hj
  have hmZ0 := p_blkMem ho hw₀ hj; have hmZ1 := p_blkMem hZ1 hw₁ hj; have s2 := p_lt hs (pc 2)
  exact ((p_lt ht (pc 12)).ite (p_unifEqPredHas isConst bG hG1 hG2 hUs hwG hoGU ht hs hj)
    ((p_eq ht (pc 12)).ite (s2.ite hmU hmZa) ((p_eq ht (pc 13)).ite (s2.ite hmZa hmU)
    ((p_lt ht (pc 26)).ite (p_unifEqPredHas isConst b₀ h01 h02 ho hw₀ ho0 (p_sub ht (pc 14)) hs hj)
    ((p_eq ht (pc 26)).ite bF ((p_lt ht (pc 39)).ite (p_unifEqPredHas isConst b₁ h11 h12 hZ1 hw₁
      (p_add ho0 (pc (3 * w₀))) (p_sub ht (pc 27)) hs hj)
      ((p_eq hs (pc 0)).ite hmZ1 ((p_eq hs (pc 1)).ite hmZ0 bF)))))))).of_eq fun _ ↦ by
    rw [prod2PredHas_def]; dsimp only [w₀, w₁, wG]; simp only [decide_eq_true_eq]

private lemma p_gesqrtPredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (bY bG : ℕ) {fY1 fY2 fG1 fG2 foff ft fs fj : γ → ℕ} (hY1 : CU ea fY1)
    (hY2 : CU ea fY2) (hG1 : CU ea fG1) (hG2 : CU ea fG2) (ho : CU ea foff) (ht : CU ea ft)
    (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ gesqrtPredHas isConst bY bG (fY1 x, fY2 x) (fG1 x, fG2 x)
      (foff x) (ft x) (fs x) (fj x)) := by
  let wY := constWidth isConst bY; let wG := constWidth isConst bG
  let pc := p_const (ea := ea) (eb := unaryUnit); let bF := p_const (ea := ea) (eb :=
    encodeBool) false
  have hwY := pc wY; have hwG := pc wG; have hU1 := p_add ho hwG
  have hV1 := p_add ho (pc (2 * wG)); have hZ1 := p_add hV1 hwY
  have hoYZ := p_add hV1 (pc (2 * wY)); have hoUW := p_add hoYZ (pc (3 * wY))
  have hoGU := p_add hoUW (pc (2 * wG)); have hoZV := p_add hoGU (pc (3 * wG))
  have hmW := p_blkMem ho hwG hj; have hmU := p_blkMem hU1 hwG hj
  have hmZ := p_blkMem hZ1 hwY hj; have s2 := p_lt hs (pc 2)
  exact ((p_lt ht (pc 12)).ite (p_unifEqPredHas isConst bY hY1 hY2 hZ1 hwY hoYZ ht hs hj)
    ((p_lt ht (pc 18)).ite (p_unifPredHas isConst bG ho hwG hoUW (p_sub ht (pc 12)) hs hj)
    ((p_eq ht (pc 18)).ite ((p_eq hs (pc 0)).ite hmW ((p_eq hs (pc 1)).ite hmZ bF))
    ((p_lt ht (pc 31)).ite
      (p_unifEqPredHas isConst bG hG1 hG2 hU1 hwG hoGU (p_sub ht (pc 19)) hs hj)
    ((p_eq ht (pc 31)).ite (s2.ite hmU (hmZ.or hmW))
      ((p_eq ht (pc 32)).ite (s2.ite (hmZ.or hmW) hmU)
    ((p_lt ht (pc 45)).ite
      (p_unifEqPredHas isConst bY hZ1 hwY hV1 hwY hoZV (p_sub ht (pc 33)) hs hj)
      (s2.ite hmU (hmZ.or (p_blkMem hV1 hwY hj)))))))))).of_eq fun _ ↦ by
    rw [gesqrtPredHas_def]; dsimp only [wY, wG]; simp only [decide_eq_true_eq]

private lemma p_lePredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (bY bZ : ℕ) {fY1 fY2 fZ1 fZ2 foff ft fs fj : γ → ℕ} (hY1 : CU ea fY1)
    (hY2 : CU ea fY2) (hZ1 : CU ea fZ1) (hZ2 : CU ea fZ2) (ho : CU ea foff) (ht : CU ea ft)
    (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ lePredHas isConst bY bZ (fY1 x, fY2 x) (fZ1 x, fZ2 x)
      (foff x) (ft x) (fs x) (fj x)) := by
  let bU := bY * bZ; let wU := constWidth isConst bU; let pc := p_const (ea := ea) (eb := unaryUnit)
  have hwU := pc wU; have hoP := p_add ho hwU
  exact ((p_lt ht (pc prod2Prems)).ite
    (p_prod2PredHas isConst bY bZ bU hY1 hY2 hZ1 hZ2 ho hwU hoP ht hs hj)
    (p_gesqrtPredHas isConst bZ bU hZ1 hZ2 ho hwU (p_add hoP (pc (prod2Vars isConst bY bZ bU)))
      (p_sub ht (pc prod2Prems)) hs hj)).of_eq
    fun _ ↦ by rw [lePredHas_def]; dsimp only [bU, wU]; simp only [decide_eq_true_eq]

private lemma p_unifKPredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (k p₁ q₁ p₂ q₂ : ℕ) {fB1 fB2 fY1 fY2 foff ft fs fj : γ → ℕ}
    (hB1 : CU ea fB1) (hB2 : CU ea fB2) (hY1 : CU ea fY1) (hY2 : CU ea fY2)
    (ho : CU ea foff) (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ unifKPredHas isConst k p₁ q₁ p₂ q₂ (fB1 x, fB2 x) (fY1 x, fY2 x)
      (foff x) (ft x) (fs x) (fj x)) := by
  let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
  let w2 := constWidth isConst 2; let wV1 := constWidth isConst bV1; let wV2 :=
    constWidth isConst bV2
  let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
  let pc := p_const (ea := ea) (eb := unaryUnit)
  have hw2 := pc w2; have hwV1 := pc wV1; have hwV2 := pc wV2; have hwW1 := pc wW1; have hwW2 :=
    pc wW2
  have hV1 := p_add ho hw2; have hV2 := p_add hV1 hwV1; have hW1 := p_add hV2 hwV2
  have hW2 := p_add hW1 hwW1; have ho0 := p_add hW2 hwW2
  have ho1 := p_add ho0 (pc (unifEqVars isConst 2)); have ho2 := p_add ho1 (pc (unifVars isConst k))
  have ho3 := p_add ho2 (pc (powVars isConst p₁ 2 bV1)); have ho4 :=
    p_add ho3 (pc (powVars isConst q₁ k bW1))
  have ho5 := p_add ho4 (pc (leVars isConst bV1 bW1)); have ho6 :=
    p_add ho5 (pc (powVars isConst p₂ 2 bV2))
  have ho7 := p_add ho6 (pc (powVars isConst q₂ k bW2))
  let t1 := unifEqPrems; let t2 := t1 + unifPrems; let t3 := t2 + powPrems p₁
  let t4 := t3 + powPrems q₁; let t5 := t4 + lePrems; let t6 := t5 + powPrems p₂
  let t7 := t6 + powPrems q₂
  exact ((p_lt ht (pc t1)).ite (p_unifEqPredHas isConst 2 ho hw2 hB1 hB2 ho0 ht hs hj)
    ((p_lt ht (pc t2)).ite (p_unifPredHas isConst k hY1 hY2 ho1 (p_sub ht (pc t1)) hs hj)
    ((p_lt ht (pc t3)).ite
      (p_powPredHas isConst p₁ 2 bV1 ho hw2 hV1 hwV1 ho2 (p_sub ht (pc t2)) hs hj)
    ((p_lt ht (pc t4)).ite
      (p_powPredHas isConst q₁ k bW1 hY1 hY2 hW1 hwW1 ho3 (p_sub ht (pc t3)) hs hj)
    ((p_lt ht (pc t5)).ite
      (p_lePredHas isConst bV1 bW1 hV1 hwV1 hW1 hwW1 ho4 (p_sub ht (pc t4)) hs hj)
    ((p_lt ht (pc t6)).ite
      (p_powPredHas isConst p₂ 2 bV2 ho hw2 hV2 hwV2 ho5 (p_sub ht (pc t5)) hs hj)
    ((p_lt ht (pc t7)).ite
      (p_powPredHas isConst q₂ k bW2 hY1 hY2 hW2 hwW2 ho6 (p_sub ht (pc t6)) hs hj)
      (p_lePredHas isConst bW2 bV2 hW2 hwW2 hV2 hwV2 ho7 (p_sub ht (pc t7)) hs hj)))))))).of_eq
    fun _ ↦ by
      rw [unifKPredHas_def]; dsimp only [bV1, bV2, bW1, bW2, w2, wV1, wV2, wW1, wW2, t1, t2, t3,
        t4, t5, t6, t7]; simp only [decide_eq_true_eq]

private lemma p_flipPredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) {fB1 fB2 fF1 fF2 fG11 fG12 fG21 fG22 foff ft fs fj : γ → ℕ}
    (hB1 : CU ea fB1) (hB2 : CU ea fB2) (hF1 : CU ea fF1) (hF2 : CU ea fF2)
    (hG11 : CU ea fG11) (hG12 : CU ea fG12) (hG21 : CU ea fG21) (hG22 : CU ea fG22)
    (ho : CU ea foff) (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ flipPredHas isConst (fB1 x, fB2 x) (fF1 x, fF2 x)
      (fG11 x, fG12 x) (fG21 x, fG22 x) (foff x) (ft x) (fs x) (fj x)) := by
  let w4 := constWidth isConst 4; let w3 := constWidth isConst 3
  let pc := p_const (ea := ea) (eb := unaryUnit); let bF := p_const (ea := ea) (eb :=
    encodeBool) false
  have hw4 := pc w4; have hw3 := pc w3; have hZ1 := p_add ho hw4; have hZ2 := p_add hZ1 hw3
  have ho0 := p_add hZ2 hw3; have ho1 := p_add ho0 (pc (unifKVars isConst 4 5 3 9 4))
  have ho2 := p_add ho1 (pc (unifKVars isConst 2 1 2 3 2))
  have ho3 := p_add ho2 (pc (unifKVars isConst 3 3 2 5 3))
  let t1 := unifKPrems 5 3 9 4; let t2 := t1 + unifKPrems 1 2 3 2; let t3 := t2 + 2
  let uPre := unifKPrems 3 2 5 3; let t4 := t3 + uPre + 2
  have hmU := p_blkMem ho hw4 hj; have hmZ1 := p_blkMem hZ1 hw3 hj; have hmZ2 := p_blkMem hZ2 hw3 hj
  have hmF := p_blkMem hF1 hF2 hj; have hmG1 := p_blkMem hG11 hG12 hj
  have hmG2 := p_blkMem hG21 hG22 hj; have s2 := p_lt hs (pc 2)
  have s0 := p_eq hs (pc 0); have s1 := p_eq hs (pc 1); have hdt3 := p_sub ht (pc t3)
  have hdt4 := p_sub ht (pc t4)
  exact ((p_lt ht (pc t1)).ite (p_unifKPredHas isConst 4 5 3 9 4 hB1 hB2 ho hw4 ho0 ht hs hj)
    ((p_lt ht (pc t2)).ite
      (p_unifKPredHas isConst 2 1 2 3 2 hB1 hB2 hF1 hF2 ho1 (p_sub ht (pc t1)) hs hj)
    ((p_eq ht (pc t2)).ite (s2.ite ((hmF.or hmG1).or hmG2) hmU)
    ((p_eq ht (pc (t2 + 1))).ite (s0.ite hmG1 (s1.ite hmG2 hmF))
    ((p_lt ht (pc t4)).ite ((p_lt hdt3 (pc uPre)).ite
      (p_unifKPredHas isConst 3 3 2 5 3 hB1 hB2 hZ1 hw3 ho2 hdt3 hs hj)
      ((p_eq hdt3 (pc uPre)).ite (s0.ite hmZ1 (s1.ite hmG1 bF)) (s2.ite hmU (hmG1.or hmZ1))))
      ((p_lt hdt4 (pc uPre)).ite (p_unifKPredHas isConst 3 3 2 5 3 hB1 hB2 hZ2 hw3 ho3 hdt4 hs hj)
        ((p_eq hdt4 (pc uPre)).ite (s0.ite hmZ2 (s1.ite hmG2 bF))
          (s2.ite hmU (hmG2.or hmZ2))))))))).of_eq fun _ ↦ by
    rw [flipPredHas_def]; dsimp only [w4, w3, t1, t2, t3, t4, uPre]; simp only [decide_eq_true_eq]

private lemma satBasePredHas_congr_arg {isConst : Bool} {kU p₁ q₁ p₂ q₂ : ℕ}
    {B F : Blk} {e₁ e₂ s₁ s₂ sb₁ sb₂ : ℕ → Bool} {off t s j : ℕ}
    (he : e₁ j = e₂ j) (hs : s₁ j = s₂ j) (hsb : sb₁ j = sb₂ j) :
    satBasePredHas isConst kU p₁ q₁ p₂ q₂ B F e₁ s₁ sb₁ off t s j =
      satBasePredHas isConst kU p₁ q₁ p₂ q₂ B F e₂ s₂ sb₂ off t s j := by
  simp only [satBasePredHas_def, he, hs, hsb]

private lemma p_satBasePredHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    (isConst : Bool) (kU p₁ q₁ p₂ q₂ : ℕ)
    {fB1 fB2 fF1 fF2 foff ft fs fj : γ → ℕ} {feHas fsHas fsbHas : γ → Bool}
    (hB1 : CU ea fB1) (hB2 : CU ea fB2) (hF1 : CU ea fF1) (hF2 : CU ea fF2)
    (heHas : CB ea feHas) (hsHas : CB ea fsHas) (hsbHas : CB ea fsbHas)
    (ho : CU ea foff) (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ satBasePredHas isConst kU p₁ q₁ p₂ q₂ (fB1 x, fB2 x) (fF1 x, fF2 x)
      (fun _ ↦ feHas x) (fun _ ↦ fsHas x) (fun _ ↦ fsbHas x) (foff x) (ft x) (fs x) (fj x)) := by
  let wU := constWidth isConst kU; let t1 := unifKPrems p₁ q₁ p₂ q₂
  let pc := p_const (ea := ea) (eb := unaryUnit); let bF := p_const (ea := ea) (eb :=
    encodeBool) false
  have hwU := pc wU; have hmU := p_blkMem ho hwU hj; have hmF := p_blkMem hF1 hF2 hj
  exact ((p_lt ht (pc t1)).ite
    (p_unifKPredHas isConst kU p₁ q₁ p₂ q₂ hB1 hB2 ho hwU (p_add ho hwU) ht hs hj)
    ((p_eq ht (pc t1)).ite ((p_eq hs (pc 0)).ite hmU
      ((p_eq hs (pc 1)).ite ((heHas.or hsHas).or hsbHas) bF))
      ((p_lt hs (pc 2)).ite hmF (((hsHas.or hsbHas).or heHas).or hmU)))).of_eq fun _ ↦ by
    rw [satBasePredHas_def]; dsimp only [wU, t1]; simp only [decide_eq_true_eq]

private lemma p_aeipXW {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fw : γ → ℕ} (hw : CU ea fw) : CU ea (fun x ↦ aeipXW isConst (fw x)) := by
  cases isConst <;> [exact (p_const 1).of_eq fun _ ↦ rfl; exact hw.of_eq fun _ ↦ rfl]

private lemma p_aeipYW {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fw : γ → ℕ} (hw : CU ea fw) : CU ea (fun x ↦ aeipYW isConst (fw x)) := by
  cases isConst <;> [exact (p_const 1).of_eq fun _ ↦ rfl; exact hw.of_eq fun _ ↦ rfl]

private def aeipR2 (isConst : Bool) (wX wY : ℕ) : ℕ :=
  6 * aeipXW isConst wX + 6 * aeipYW isConst wY
private def aeipR3 (isConst : Bool) (wX wY : ℕ) : ℕ := aeipR2 isConst wX wY + 9
private def aeipR4 (N : ℕ) (isConst : Bool) (wX wY : ℕ) : ℕ :=
  aeipR3 isConst wX wY + 3 * (4 * N + 1)
private def aeipR5 (N : ℕ) (isConst : Bool) (wX wY : ℕ) : ℕ :=
  aeipR4 N isConst wX wY + (4 * N + 4) * unifKVars isConst 2 1 2 3 2
private def aeipR6 (N : ℕ) (isConst : Bool) (wX wY : ℕ) : ℕ :=
  aeipR5 N isConst wX wY + 2 * (4 * N + 1) * flipVars isConst
private def aeipR7 (N : ℕ) (isConst : Bool) (wX wY : ℕ) : ℕ :=
  aeipR6 N isConst wX wY + 4 * satBaseVars isConst 2 1 2 3 2
private def aeipR8 (N : ℕ) (isConst : Bool) (wX wY : ℕ) : ℕ :=
  aeipR7 N isConst wX wY + (8 * (4 * N) * (4 * N) + 2) * satBaseVars isConst 3 3 2 5 3
private def aeipC2 (N : ℕ) : ℕ := 54 + 2 * (4 * N + 1) + 2 * (4 * N) * (4 * N)
private def aeipC3 (N : ℕ) : ℕ := aeipC2 N + (4 * N + 4) * unifKPrems 1 2 3 2
private def aeipC4 (N : ℕ) : ℕ := aeipC3 N + 2 * (4 * N + 1) * flipPrems
private def aeipC5 (N : ℕ) : ℕ := aeipC4 N + 4 * satBasePrems 1 2 3 2
private def aeipC6 (N : ℕ) : ℕ :=
  aeipC5 N + (8 * (4 * N) * (4 * N) + 2) * satBasePrems 3 2 5 3

private lemma pAeipR2 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fwX fwY : γ → ℕ} (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR2 c (fwX x) (fwY x)) :=
  p_add (p_mul (p_const 6) (p_aeipXW c hx)) (p_mul (p_const 6) (p_aeipYW c hy))
private lemma pAeipR3 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fwX fwY : γ → ℕ} (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR3 c (fwX x) (fwY x)) := p_add (pAeipR2 c hx hy) (p_const 9)
private lemma pAeipR4 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fN fwX fwY : γ → ℕ} (hN : CU ea fN) (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR4 (fN x) c (fwX x) (fwY x)) :=
  p_add (pAeipR3 c hx hy) (p_mul (p_const 3) (p_add (p_mul (p_const 4) hN) (p_const 1)))
private lemma pAeipR5 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fN fwX fwY : γ → ℕ} (hN : CU ea fN) (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR5 (fN x) c (fwX x) (fwY x)) :=
  p_add (pAeipR4 c hN hx hy)
    (p_mul (p_add (p_mul (p_const 4) hN) (p_const 4)) (p_const (unifKVars c 2 1 2 3 2)))
private lemma pAeipR6 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fN fwX fwY : γ → ℕ} (hN : CU ea fN) (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR6 (fN x) c (fwX x) (fwY x)) :=
  p_add (pAeipR5 c hN hx hy)
    (p_mul (p_mul (p_const 2) (p_add (p_mul (p_const 4) hN) (p_const 1))) (p_const (flipVars c)))
private lemma pAeipR7 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fN fwX fwY : γ → ℕ} (hN : CU ea fN) (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR7 (fN x) c (fwX x) (fwY x)) :=
  p_add (pAeipR6 c hN hx hy) (p_const (4 * satBaseVars c 2 1 2 3 2))
private lemma pAeipR8 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (c : Bool)
    {fN fwX fwY : γ → ℕ} (hN : CU ea fN) (hx : CU ea fwX) (hy : CU ea fwY) :
    CU ea (fun x ↦ aeipR8 (fN x) c (fwX x) (fwY x)) :=
  have hk := p_mul (p_const 4) hN
  p_add (pAeipR7 c hN hx hy)
    (p_mul (p_add (p_mul (p_mul (p_const 8) hk) hk) (p_const 2))
      (p_const (satBaseVars c 3 3 2 5 3)))
private lemma pAeipC2 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {fN : γ → ℕ} (hN : CU ea fN) :
    CU ea (fun x ↦ aeipC2 (fN x)) :=
  have hk := p_mul (p_const 4) hN
  p_add (p_add (p_const 54) (p_mul (p_const 2) (p_add hk (p_const 1))))
    (p_mul (p_mul (p_const 2) hk) hk)
private lemma pAeipC3 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {fN : γ → ℕ} (hN : CU ea fN) :
    CU ea (fun x ↦ aeipC3 (fN x)) :=
  p_add (pAeipC2 hN)
    (p_mul (p_add (p_mul (p_const 4) hN) (p_const 4)) (p_const (unifKPrems 1 2 3 2)))
private lemma pAeipC4 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {fN : γ → ℕ} (hN : CU ea fN) :
    CU ea (fun x ↦ aeipC4 (fN x)) :=
  p_add (pAeipC3 hN)
    (p_mul (p_mul (p_const 2) (p_add (p_mul (p_const 4) hN) (p_const 1))) (p_const flipPrems))
private lemma pAeipC5 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {fN : γ → ℕ} (hN : CU ea fN) :
    CU ea (fun x ↦ aeipC5 (fN x)) := p_add (pAeipC4 hN) (p_const (4 * satBasePrems 1 2 3 2))
private lemma pAeipC6 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {fN : γ → ℕ} (hN : CU ea fN) :
    CU ea (fun x ↦ aeipC6 (fN x)) :=
  have hk := p_mul (p_const 4) hN
  p_add (pAeipC5 hN)
    (p_mul (p_add (p_mul (p_mul (p_const 8) hk) hk) (p_const 2)) (p_const (satBasePrems 3 2 5 3)))

private lemma p_aeipNumVars {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY : γ → ℕ} (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY) :
    CU ea (fun x ↦ aeipNumVars (fN x) isConst (fwX x) (fwY x)) :=
  have hN2 := p_mul hN hN
  (p_add (pAeipR8 isConst hN hwX hwY) (p_mul (p_mul (p_const 6) (p_mul hN2 hN2))
    (p_const (satBaseVars isConst 105 114 17 47 7)))).of_eq fun x ↦ by
    dsimp only [aeipR2, aeipR3, aeipR4, aeipR5, aeipR6, aeipR7, aeipR8]
    have hmul : 6 * (fN x * fN x * (fN x * fN x)) = 6 * (fN x) ^ 4 := by ring
    rw [hmul]; rfl

private lemma p_aeipNumPrems {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {fN : γ → ℕ} (hN : CU ea fN) : CU ea (fun x ↦ aeipNumPrems (fN x)) :=
  have hN2 := p_mul hN hN
  (p_add (pAeipC6 hN) (p_mul (p_mul (p_const 6) (p_mul hN2 hN2))
    (p_const (satBasePrems 114 17 47 7)))).of_eq fun x ↦ by
    rw [aeipNumPrems_eq]; dsimp only [aeipC2, aeipC3, aeipC4, aeipC5, aeipC6]
    have hmul : 6 * (fN x * fN x * (fN x * fN x)) = 6 * (fN x) ^ 4 := by ring
    rw [hmul]

private lemma p_aeipIsW {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY fj : γ → ℕ} (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY)
    (hj : CU ea fj) : CB ea (fun x ↦ aeipIsW (fN x) isConst (fwX x) (fwY x) (fj x)) :=
  have hreg3 := pAeipR3 isConst hwX hwY
  ((p_le hreg3 hj).and ((p_lt hj (pAeipR4 isConst hN hwX hwY)).and
    (p_eq (p_mod (p_sub hj hreg3) (p_const 3)) (p_const 0)))).of_eq fun _ ↦ by
    rw [aeipIsW_def]; dsimp only; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [aeipR2, aeipR3, aeipR4]

private lemma p_aeipVFilter {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY fj : γ → ℕ} {fOk : γ → ℕ → Bool} (hN : CU ea fN) (hwX : CU ea fwX)
    (hwY : CU ea fwY) (hOk : CB ea (fun x ↦ fOk x ((fj x - aeipR3 isConst (fwX x) (fwY x)) / 3)))
    (hj : CU ea fj) : CB ea (fun x ↦ aeipVFilter (fN x) isConst (fwX x) (fwY x) (fOk x) (fj x)) :=
  have hreg3 := pAeipR3 isConst hwX hwY
  (((p_le hreg3 hj).and ((p_lt hj (pAeipR4 isConst hN hwX hwY)).and
    (p_eq (p_mod (p_sub hj hreg3) (p_const 3)) (p_const 1)))).and hOk).of_eq fun _ ↦ by
    rw [aeipVFilter_def]; dsimp only; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [aeipR2, aeipR3, aeipR4, and_assoc]

private lemma p_aeipVbFilter {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY fj : γ → ℕ} {fOk : γ → ℕ → Bool} (hN : CU ea fN) (hwX : CU ea fwX)
    (hwY : CU ea fwY) (hOk : CB ea (fun x ↦ fOk x ((fj x - aeipR3 isConst (fwX x) (fwY x)) / 3)))
    (hj : CU ea fj) : CB ea (fun x ↦ aeipVbFilter (fN x) isConst (fwX x) (fwY x) (fOk x) (fj x)) :=
  have hreg3 := pAeipR3 isConst hwX hwY
  (((p_le hreg3 hj).and ((p_lt hj (pAeipR4 isConst hN hwX hwY)).and
    (p_eq (p_mod (p_sub hj hreg3) (p_const 3)) (p_const 2)))).and hOk).of_eq fun _ ↦ by
    rw [aeipVbFilter_def]; dsimp only; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; simp only [aeipR2, aeipR3, aeipR4, and_assoc]

private lemma p_aeipIsVVbF {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY fj : γ → ℕ} (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY)
    (hj : CU ea fj) : CB ea (fun x ↦ aeipIsVVbF (fN x) isConst (fwX x) (fwY x) (fj x)) :=
  have hr2 := pAeipR2 isConst hwX hwY; have hr3 := pAeipR3 isConst hwX hwY
  have hmod := p_mod (p_sub hj hr3) (p_const 3)
  ((p_eq hj (p_add hr2 (p_const 1))).or
    ((p_le hr3 hj).and ((p_lt hj (pAeipR4 isConst hN hwX hwY)).and
      ((p_eq hmod (p_const 1)).or (p_eq hmod (p_const 2)))))).of_eq fun _ ↦ by
    rw [aeipIsVVbF_def]; dsimp only; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [aeipR2, aeipR3, aeipR4]

private lemma p_aeipEHas {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    (uX1 uX2 uY1 uY2 uZ : Bool) {fwX fwY fj : γ → ℕ} (hwX : CU ea fwX) (hwY : CU ea fwY)
    (hj : CU ea fj) : CB ea (fun x ↦ aeipEHas isConst (fwX x) (fwY x) uX1 uX2 uY1 uY2 uZ (fj x)) :=
  have hxW := p_aeipXW isConst hwX; have hyW := p_aeipYW isConst hwY
  have hr1 := p_mul (p_const 6) hxW; have hr2 := pAeipR2 isConst hwX hwY
  ((((((p_const uX1).and (p_blkMem (p_const 0) hxW hj)).or
    ((p_const uX2).and (p_blkMem hxW hxW hj))).or
    ((p_const uY1).and (p_blkMem hr1 hyW hj))).or
    ((p_const uY2).and (p_blkMem (p_add hr1 hyW) hyW hj))).or
    ((p_const uZ).and (p_blkMem (p_add hr2 (p_const 2)) (p_const 1) hj))).of_eq fun _ ↦ by
    rw [aeipEHas_def]; rfl

private lemma p_aeipPreambleBit {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fwX fwY ft fs fj : γ → ℕ} (hwX : CU ea fwX) (hwY : CU ea fwY)
    (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ aeipPreambleBit isConst (fwX x) (fwY x) (ft x) (fs x) (fj x)) := by
  let pc := p_const (ea := ea) (eb := unaryUnit)
  let bF := p_const (ea := ea) (eb := encodeBool) false
  have hxW := p_aeipXW isConst hwX; have hyW := p_aeipYW isConst hwY
  have hr1 := p_mul (pc 6) hxW; have hr2 := pAeipR2 isConst hwX hwY
  have hmX1 := p_blkMem (pc 0) hxW hj; have hmX2 := p_blkMem hxW hxW hj
  have hmY1 := p_blkMem hr1 hyW hj; have hmY2 := p_blkMem (p_add hr1 hyW) hyW hj
  have hmZ := p_blkMem (p_add hr2 (pc 2)) (pc 1) hj
  have hmUX := p_blkMem (p_add hr2 (pc 3)) (pc 1) hj
  have hmUY := p_blkMem (p_add hr2 (pc 4)) (pc 1) hj
  have s0 := p_eq hs (pc 0); have s1 := p_eq hs (pc 1); have s2 := p_lt hs (pc 2)
  have h1 := p_triplePredHas (pc 0) hxW (p_mul (pc 2) hxW) hxW (p_mul (pc 3) hxW) hxW ht hs hj
  have h2 := p_triplePredHas hxW hxW (p_mul (pc 4) hxW) hxW
    (p_mul (pc 5) hxW) hxW (p_sub ht (pc 6)) hs hj
  have h3 := p_triplePredHas hr1 hyW (p_add hr1 (p_mul (pc 2) hyW)) hyW
    (p_add hr1 (p_mul (pc 3) hyW)) hyW (p_sub ht (pc 12)) hs hj
  have h4 := p_triplePredHas (p_add hr1 hyW) hyW (p_add hr1 (p_mul (pc 4) hyW)) hyW
    (p_add hr1 (p_mul (pc 5) hyW)) hyW (p_sub ht (pc 18)) hs hj
  have h5 := p_unifEqPredHas isConst 2 (p_add hr2 (pc 1)) (pc 1) hr2 (pc 1)
    (p_add hr2 (pc 6)) (p_sub ht (pc 37)) hs hj
  have hmid := (p_eq ht (pc 24)).ite (s0.ite hmX1 (s1.ite hmUX bF))
    ((p_eq ht (pc 25)).ite (s0.ite hmX2 (s1.ite hmUX bF))
    ((p_eq ht (pc 26)).ite (s2.ite hmX1 (hmX2.or hmUX))
    ((p_eq ht (pc 27)).ite (s2.ite hmX2 (hmX1.or hmUX))
    ((p_eq ht (pc 28)).ite (s2.ite hmUX (hmX1.or hmX2))
    ((p_eq ht (pc 29)).ite (s0.ite hmY1 (s1.ite hmUY bF))
    ((p_eq ht (pc 30)).ite (s0.ite hmY2 (s1.ite hmUY bF))
    ((p_eq ht (pc 31)).ite (s2.ite hmY1 (hmY2.or hmUY))
    ((p_eq ht (pc 32)).ite (s2.ite hmY2 (hmY1.or hmUY))
    ((p_eq ht (pc 33)).ite (s2.ite hmUY (hmY1.or hmY2))
    ((p_eq ht (pc 34)).ite (s0.ite (((hmX1.or hmX2).or hmY1).or hmY2) (s1.ite hmZ bF))
    ((p_eq ht (pc 35)).ite (s0.ite ((hmX1.or hmX2).or hmZ) (s1.ite (hmY1.or hmY2) bF))
    ((p_eq ht (pc 36)).ite (s0.ite ((hmY1.or hmY2).or hmZ) (s1.ite (hmX1.or hmX2) bF))
    ((p_lt ht (pc 49)).ite h5 bF)))))))))))))
  exact ((p_lt ht (pc 6)).ite h1 ((p_lt ht (pc 12)).ite h2
    ((p_lt ht (pc 18)).ite h3 ((p_lt ht (pc 24)).ite h4 hmid)))).of_eq fun _ ↦ by
    rw [aeipPreambleBit_def]; dsimp only [aeipR2]; simp only [decide_eq_true_eq]

private lemma p_aeipConclBit {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN ftIdx fwX fwY fs fj : γ → ℕ} (hN : CU ea fN) (htIdx : CU ea ftIdx)
    (hwX : CU ea fwX) (hwY : CU ea fwY) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ aeipConclBit (fN x) (ftIdx x) isConst (fwX x) (fwY x) (fs x) (fj x)) :=
  have hr2 := pAeipR2 isConst hwX hwY; have hr3 := pAeipR3 isConst hwX hwY
  have hcoord := p_div (p_sub hj hr3) (p_const 3); have h4t := p_mul (p_const 4) htIdx
  ((p_lt hs (p_const 2)).ite (p_eq hj (p_add hr2 (p_const 1)))
    (((p_aeipIsW isConst hN hwX hwY hj).or
      (p_aeipVFilter isConst hN hwX hwY (fOk :=
        fun x z ↦ decide (z = 4 * ftIdx x)) (p_eq hcoord h4t) hj)).or
      (p_aeipVbFilter isConst hN hwX hwY (fOk := fun x z ↦ decide (z ≠ 4 * ftIdx x))
        (p_ne hcoord h4t) hj))).of_eq fun _ ↦ by
    rw [aeipConclBit_def]; simp only [aeipR2, decide_eq_true_eq]; rfl

private def aeipPremBitMid (N : ℕ) (isConst : Bool) (wX wY t s j : ℕ) : Bool :=
  let k := 4 * N; let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let blkF : Blk := (r2 + 1, 1); let blkG : Blk := (r2 + 5, 1); let c1 := 54 + 2 * (k + 1)
  if t < 49 then aeipPreambleBit isConst wX wY t s j
  else if t = 49 then
    if s = 0 then aeipIsW N isConst wX wY j else if s =
      1 then blkMem blkF j || blkMem blkG j else false
  else if t = 50 then
    if s < 2 then aeipIsW N isConst wX wY j else aeipEHas isConst wX wY true true true true true j
  else if t = 51 then
    if s = 0 then aeipIsVVbF N isConst wX wY j
    else if s = 1 then aeipEHas isConst wX wY true true true true true j
    else aeipIsW N isConst wX wY j
  else if t = 52 then
    if s < 2 then blkMem blkF j
    else aeipVFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
  else if t = 53 then
    if s < 2 then blkMem blkF j
    else aeipVbFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
  else if t < c1 then
    let dt := t - 54; let idx := dt / 2; let Wi : Blk := (r3 + 3 * idx, 1)
    let Vi : Blk := (r3 + 3 * idx + 1, 1); let Vbi : Blk := (r3 + 3 * idx + 2, 1)
    if dt % 2 = 0 then
      if s < 2 then blkMem Vi j || blkMem Vbi j else blkMem Wi j || blkMem blkF j
    else if s = 0 then blkMem Vi j else if s = 1 then blkMem Vbi j else blkMem Wi j
  else
    let dt := t - c1; let neg := k * k ≤ dt; let qr := if neg then dt - k * k else dt
    let i := qr / k; let l := qr % k
    if i < l then
      if s < 2 then blkMem blkF j
      else if neg then aeipVFilter N isConst wX wY (fun z ↦ decide (z = k)) j ||
        aeipVbFilter N isConst wX wY (fun z ↦ decide (z = i ∨ z = l)) j || aeipIsW N isConst wX wY j
      else aeipVFilter N isConst wX wY (fun z ↦ decide (z = i ∨ z = l)) j ||
        aeipVbFilter N isConst wX wY (fun z ↦ decide (z = k)) j || aeipIsW N isConst wX wY j
    else false

private lemma p_aeipPremBit_mid {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY ft fs fj : γ → ℕ} (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY)
    (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ aeipPremBitMid (fN x) isConst (fwX x) (fwY x) (ft x) (fs x) (fj x)) := by
  let pc := p_const (ea := ea) (eb := unaryUnit)
  let bF := p_const (ea := ea) (eb := encodeBool) false
  have hk := p_mul (pc 4) hN; have hr2 := pAeipR2 isConst hwX hwY
  have hr3 := pAeipR3 isConst hwX hwY
  have hc1 := p_add (pc 54) (p_mul (pc 2) (p_add hk (pc 1)))
  have hmF := p_blkMem (p_add hr2 (pc 1)) (pc 1) hj
  have hmG := p_blkMem (p_add hr2 (pc 5)) (pc 1) hj
  have hW := p_aeipIsW isConst hN hwX hwY hj
  have hE := p_aeipEHas isConst true true true true true hwX hwY hj
  have hVVbF := p_aeipIsVVbF isConst hN hwX hwY hj
  have hVt := p_aeipVFilter isConst hN hwX hwY (fOk := fun _ _ ↦ true) (p_const true) hj
  have hVbt := p_aeipVbFilter isConst hN hwX hwY (fOk := fun _ _ ↦ true) (p_const true) hj
  have s0 := p_eq hs (pc 0); have s1 := p_eq hs (pc 1); have s2 := p_lt hs (pc 2)
  have hdt1 := p_sub ht (pc 54); have hWi := p_add hr3 (p_mul (pc 3) (p_div hdt1 (pc 2)))
  have hmWi := p_blkMem hWi (pc 1) hj; have hmVi := p_blkMem (p_add hWi (pc 1)) (pc 1) hj
  have hmVbi := p_blkMem (p_add hWi (pc 2)) (pc 1) hj
  have hC1Br := (p_eq (p_mod hdt1 (pc 2)) (pc 0)).ite
    (s2.ite (hmVi.or hmVbi) (hmWi.or hmF)) (s0.ite hmVi (s1.ite hmVbi hmWi))
  have hdt2 := p_sub ht hc1; have hkk := p_mul hk hk; have hneg := p_le hkk hdt2
  have hqr := hneg.ite (p_sub hdt2 hkk) hdt2; have hi := p_div hqr hk; have hl := p_mod hqr hk
  have hcoord := p_div (p_sub hj hr3) (pc 3)
  let qk (x : γ) (z : ℕ) := decide (z = 4 * fN x)
  let qil (x : γ) (z : ℕ) :=
    let qr := if 4 * fN x * (4 * fN x) ≤ ft x - (54 + 2 * (4 * fN x + 1)) then
      ft x - (54 + 2 * (4 * fN x + 1)) - 4 * fN x * (4 * fN x)
      else ft x - (54 + 2 * (4 * fN x + 1))
    decide (z = qr / (4 * fN x) ∨ z = qr % (4 * fN x))
  have hVk := p_aeipVFilter isConst hN hwX hwY (fOk := qk) (p_eq hcoord hk) hj
  have hVbk := p_aeipVbFilter isConst hN hwX hwY (fOk := qk) (p_eq hcoord hk) hj
  have hilOk : CB ea (fun x ↦ qil x ((fj x - aeipR3 isConst (fwX x) (fwY x)) / 3)) :=
    ((p_eq hcoord hi).or (p_eq hcoord hl)).of_eq fun _ ↦ by
      simp only [qil, Bool.decide_or, decide_eq_true_eq]
  have hVil := p_aeipVFilter isConst hN hwX hwY (fOk := qil) hilOk hj
  have hVbil := p_aeipVbFilter isConst hN hwX hwY (fOk := qil) hilOk hj
  have hC2Br := (p_lt hi hl).ite
    (s2.ite hmF (hneg.ite ((hVk.or hVbil).or hW) ((hVil.or hVbk).or hW))) bF
  exact ((p_lt ht (pc 49)).ite (p_aeipPreambleBit isConst hwX hwY ht hs hj)
    ((p_eq ht (pc 49)).ite (s0.ite hW (s1.ite (hmF.or hmG) bF))
    ((p_eq ht (pc 50)).ite (s2.ite hW hE) ((p_eq ht (pc 51)).ite (s0.ite hVVbF (s1.ite hE hW))
    ((p_eq ht (pc 52)).ite (s2.ite hmF (hVt.or hW)) ((p_eq ht (pc 53)).ite (s2.ite hmF (hVbt.or hW))
    ((p_lt ht hc1).ite hC1Br hC2Br))))))).of_eq fun _ ↦ by
    dsimp only [aeipPremBitMid, qk, qil]; simp only [decide_eq_true_eq]

private def aeipPremBitUf2 (N : ℕ) (isConst : Bool) (wX wY t s j : ℕ) : Bool :=
  let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
  let r4 := aeipR4 N isConst wX wY; let r5 := aeipR5 N isConst wX wY
  let r6 := aeipR6 N isConst wX wY; let vU2 := unifKVars isConst 2 1 2 3 2
  let vFl := flipVars isConst; let vS2 := satBaseVars isConst 2 1 2 3 2
  let pU2 := unifKPrems 1 2 3 2; let pFl := flipPrems; let pS2 := satBasePrems 1 2 3 2
  if t < aeipC3 N then
    let idx := (t - aeipC2 N) / pU2; let lt := (t - aeipC2 N) % pU2
    let tgt : Blk := if idx = 0 then (r2 + 3, 1) else if idx = 1 then (r2 + 4, 1)
      else if idx = 2 then (r2 + 2, 1) else (r3 + 3 * (idx - 3), 1)
    unifKPredHas isConst 2 1 2 3 2 (r2, 1) tgt (r4 + idx * vU2) lt s j
  else if t < aeipC4 N then
    let idx := (t - aeipC3 N) / pFl; let lt := (t - aeipC3 N) % pFl; let i := idx / 2
    let tgt : Blk := if idx % 2 = 0 then (r3 + 3 * i + 1, 1) else (r3 + 3 * i + 2, 1)
    flipPredHas isConst (r2, 1) (r2 + 1, 1) (r2 + 5, 1) tgt (r5 + idx * vFl) lt s j
  else
    let idx := (t - aeipC4 N) / pS2; let lt := (t - aeipC4 N) % pS2
    let eHas := if idx = 0 then aeipEHas isConst wX wY true true true false true
      else if idx = 1 then aeipEHas isConst wX wY true true false true true
      else if idx = 2 then aeipEHas isConst wX wY true false true true true
      else aeipEHas isConst wX wY false true true true true
    satBasePredHas isConst 2 1 2 3 2 (r2, 1) (r2 + 1, 1) eHas
      (aeipVFilter N isConst wX wY (fun z ↦ decide (z =
        4 * N))) (fun _ ↦ false) (r6 + idx * vS2) lt s j

private lemma p_aeipPremBit_uf2 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY ft fs fj : γ → ℕ} (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY)
    (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ aeipPremBitUf2 (fN x) isConst (fwX x) (fwY x) (ft x) (fs x) (fj x)) := by
  let pc := p_const (ea := ea) (eb := unaryUnit)
  have hk := p_mul (pc 4) hN; have hr2 := pAeipR2 isConst hwX hwY
  have hr3 := pAeipR3 isConst hwX hwY; have hr4 := pAeipR4 isConst hN hwX hwY
  have hr5 := pAeipR5 isConst hN hwX hwY; have hr6 := pAeipR6 isConst hN hwX hwY
  have hc2 := pAeipC2 hN; have hc3 := pAeipC3 hN; have hc4 := pAeipC4 hN
  let vU2 := unifKVars isConst 2 1 2 3 2; let vFl := flipVars isConst
  let vS2 := satBaseVars isConst 2 1 2 3 2; let pU2 := unifKPrems 1 2 3 2
  let pFl := flipPrems; let pS2 := satBasePrems 1 2 3 2
  have hdt3 := p_sub ht hc2; have hidx3 := p_div hdt3 (pc pU2)
  have hTgt3 := (p_eq hidx3 (pc 0)).ite (p_add hr2 (pc 3))
    ((p_eq hidx3 (pc 1)).ite (p_add hr2 (pc 4))
    ((p_eq hidx3 (pc 2)).ite (p_add hr2 (pc 2)) (p_add hr3 (p_mul (pc 3) (p_sub hidx3 (pc 3))))))
  have hBr3 := p_unifKPredHas isConst 2 1 2 3 2 hr2 (pc 1) hTgt3 (pc 1)
    (p_add hr4 (p_mul hidx3 (pc vU2))) (p_mod hdt3 (pc pU2)) hs hj
  have hdt4 := p_sub ht hc3; have hidx4 := p_div hdt4 (pc pFl); have hi4 := p_div hidx4 (pc 2)
  have hTgt4 := (p_eq (p_mod hidx4 (pc 2)) (pc 0)).ite
    (p_add (p_add hr3 (p_mul (pc 3) hi4)) (pc 1)) (p_add (p_add hr3 (p_mul (pc 3) hi4)) (pc 2))
  have hBr4 := p_flipPredHas isConst hr2 (pc 1) (p_add hr2 (pc 1)) (pc 1) (p_add hr2 (pc 5)) (pc 1)
    hTgt4 (pc 1) (p_add hr5 (p_mul hidx4 (pc vFl))) (p_mod hdt4 (pc pFl)) hs hj
  have hdt5 := p_sub ht hc4; have hidx5 := p_div hdt5 (pc pS2)
  have he5 := (p_eq hidx5 (pc 0)).ite (p_aeipEHas isConst true true true false true hwX hwY hj)
    ((p_eq hidx5 (pc 1)).ite (p_aeipEHas isConst true true false true true hwX hwY hj)
    ((p_eq hidx5 (pc 2)).ite (p_aeipEHas isConst true false true true true hwX hwY hj)
      (p_aeipEHas isConst false true true true true hwX hwY hj)))
  have hVk := p_aeipVFilter isConst hN hwX hwY (fOk := fun x z ↦ decide (z = 4 * fN x))
    (p_eq (p_div (p_sub hj hr3) (pc 3)) hk) hj
  have hBr5 := p_satBasePredHas isConst 2 1 2 3 2 hr2 (pc 1) (p_add hr2 (pc 1)) (pc 1) he5 hVk
    (p_const false) (p_add hr6 (p_mul hidx5 (pc vS2))) (p_mod hdt5 (pc pS2)) hs hj
  refine ((p_lt ht hc3).ite hBr3 ((p_lt ht hc4).ite hBr4 hBr5)).of_eq fun x ↦ ?_
  dsimp only [aeipPremBitUf2, vU2, vFl, vS2, pU2, pFl, pS2]
  by_cases h3 : ft x < aeipC3 (fN x)
  · simp only [h3, decide_true, ↓reduceIte]
    refine congrArg (fun Y ↦ unifKPredHas isConst 2 1 2 3 2 _ Y _ _ _ _) ?_
    simp only [aeipR2, aeipR3, decide_eq_true_eq]; split_ifs <;> rfl
  · by_cases h4 : ft x < aeipC4 (fN x)
    · simp only [h3, h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine congrArg (fun Y ↦ flipPredHas isConst _ _ _ Y _ _ _ _) ?_
      simp only [aeipR3, decide_eq_true_eq]; split_ifs <;> rfl
    · simp only [h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine satBasePredHas_congr_arg ?_ rfl rfl
      set q := (ft x - aeipC4 (fN x)) / pS2
      by_cases h0 : q = 0
      · simp only [h0, ↓reduceIte, decide_true]
      · by_cases h1 : q = 1
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte, decide_false, decide_true,
            Bool.false_eq_true]
        · by_cases h2 : q = 2
          · simp only [h2, Nat.reduceEqDiff, ↓reduceIte, decide_false, decide_true,
              Bool.false_eq_true]
          · simp only [h0, h1, h2, ↓reduceIte, decide_false, Bool.false_eq_true]

private def aeipPremBitS3 (N : ℕ) (isConst : Bool) (wX wY t s j : ℕ) : Bool :=
  let k := 4 * N; let r2 := aeipR2 isConst wX wY; let r7 := aeipR7 N isConst wX wY
  let vS3 := satBaseVars isConst 3 3 2 5 3; let pS3 := satBasePrems 3 2 5 3
  let dt := t - aeipC5 N; let idx := dt / pS3; let lt := dt % pS3; let off := r7 + idx * vS3
  if idx < 8 * k * k then
    let isH := 4 * k * k ≤ idx; let idx' := if isH then idx - 4 * k * k else idx
    let j₁ := idx' / (4 * k); let j₂ := (idx' / 4) % k; let side := idx' % 4
    let active := if isH then !isHorizGroupPair (j₁ % 4) (j₂ % 4)
      else !isVertGroupPair (j₁ % 4) (j₂ % 4)
    if active then
      let c2Has := fun z : ℕ ↦ decide (z ≠ j₁ ∧ z ≠ j₂)
      let sHas := if side < 2 then fun _ ↦ false else aeipVFilter N isConst wX wY c2Has
      let sbHas := if side < 2 then aeipVbFilter N isConst wX wY c2Has else fun _ ↦ false
      let eHas := if isH then if side % 2 = 0 then aeipEHas isConst wX wY true false true true true
          else aeipEHas isConst wX wY false true true true true
        else if side % 2 = 0 then aeipEHas isConst wX wY true true true false true
        else aeipEHas isConst wX wY true true false true true
      satBasePredHas isConst 3 3 2 5 3 (r2, 1) (r2 + 1, 1) eHas sHas sbHas off lt s j
    else false
  else
    let neg := idx = 8 * k * k + 1
    let sHas := if neg then aeipVFilter N isConst wX wY (fun z ↦ decide (z = k)) else fun _ ↦ false
    let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY (fun z ↦ decide (z =
      k))
    satBasePredHas isConst 3 3 2 5 3 (r2, 1) (r2 + 1, 1)
      (aeipEHas isConst wX wY true true true true false) sHas sbHas off lt s j

private lemma p_aeipPremBit_s3 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY ft fs fj : γ → ℕ} (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY)
    (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj) :
    CB ea (fun x ↦ aeipPremBitS3 (fN x) isConst (fwX x) (fwY x) (ft x) (fs x) (fj x)) := by
  let pc := p_const (ea := ea) (eb := unaryUnit)
  let bF := p_const (ea := ea) (eb := encodeBool) false
  have hk := p_mul (pc 4) hN; have hr2 := pAeipR2 isConst hwX hwY
  have hr3 := pAeipR3 isConst hwX hwY; have hr7 := pAeipR7 isConst hN hwX hwY
  let vS3 := satBaseVars isConst 3 3 2 5 3; let pS3 := satBasePrems 3 2 5 3
  have hdt := p_sub ht (pAeipC5 hN); have hidx := p_div hdt (pc pS3)
  have hlt := p_mod hdt (pc pS3); have hoff := p_add hr7 (p_mul hidx (pc vS3))
  have h4kk := p_mul (p_mul (pc 4) hk) hk; have h8kk := p_mul (p_mul (pc 8) hk) hk
  have hisH := p_le h4kk hidx; have hidx' := hisH.ite (p_sub hidx h4kk) hidx
  have hj1 := p_div hidx' (p_mul (pc 4) hk); have hj2 := p_mod (p_div hidx' (pc 4)) hk
  have hside := p_mod hidx' (pc 4); have hg1 := p_mod hj1 (pc 4); have hg2 := p_mod hj2 (pc 4)
  have hHGrp := (((p_eq hg1 (pc 1)).and (p_eq hg2 (pc 2))).or
    ((p_eq hg1 (pc 2)).and (p_eq hg2 (pc 1)))).or (((p_eq hg1 (pc 0)).and (p_eq hg2 (pc 3))).or
      ((p_eq hg1 (pc 3)).and (p_eq hg2 (pc 0))))
  have hVGrp := (((p_eq hg1 (pc 0)).and (p_eq hg2 (pc 1))).or
    ((p_eq hg1 (pc 1)).and (p_eq hg2 (pc 0)))).or (((p_eq hg1 (pc 2)).and (p_eq hg2 (pc 3))).or
      ((p_eq hg1 (pc 3)).and (p_eq hg2 (pc 2))))
  have hActive := hisH.ite hHGrp.not hVGrp.not; have hcoord := p_div (p_sub hj hr3) (pc 3)
  let c2f (x : γ) (z : ℕ) := let k := 4 * fN x; let idx := (ft x - aeipC5 (fN x)) / pS3
    let idx' := if 4 * k * k ≤ idx then idx - 4 * k * k else idx
    decide (z ≠ idx' / (4 * k) ∧ z ≠ (idx' / 4) % k)
  have hc2Ok : CB ea (fun x ↦ c2f x ((fj x - aeipR3 isConst (fwX x) (fwY x)) / 3)) :=
    ((p_ne hcoord hj1).and (p_ne hcoord hj2)).of_eq fun _ ↦ by
      simp only [c2f, Bool.decide_and, decide_eq_true_eq]
  have hside2 := p_lt hside (pc 2)
  have hsHas := hside2.ite bF (p_aeipVFilter isConst hN hwX hwY hc2Ok hj)
  have hsbHas := hside2.ite (p_aeipVbFilter isConst hN hwX hwY hc2Ok hj) bF
  have hse := p_eq (p_mod hside (pc 2)) (pc 0)
  have heHas := hisH.ite
    (hse.ite (p_aeipEHas isConst true false true true true hwX hwY hj)
      (p_aeipEHas isConst false true true true true hwX hwY hj))
    (hse.ite (p_aeipEHas isConst true true true false true hwX hwY hj)
      (p_aeipEHas isConst true true false true true hwX hwY hj))
  have hMain := hActive.ite (p_satBasePredHas isConst 3 3 2 5 3 hr2 (pc 1) (p_add hr2 (pc 1)) (pc 1)
    heHas hsHas hsbHas hoff hlt hs hj) bF
  have hneg := p_eq hidx (p_add h8kk (pc 1))
  have hsHasN := hneg.ite (p_aeipVFilter isConst hN hwX hwY
    (fOk := fun (x : γ) (u : ℕ) ↦ decide (u = 4 * fN x)) (p_eq hcoord hk) hj) bF
  have hsbHasN := hneg.ite bF (p_aeipVbFilter isConst hN hwX hwY
    (fOk := fun (x : γ) (u : ℕ) ↦ decide (u = 4 * fN x)) (p_eq hcoord hk) hj)
  have hElse := p_satBasePredHas isConst 3 3 2 5 3 hr2 (pc 1) (p_add hr2 (pc 1)) (pc 1)
    (p_aeipEHas isConst true true true true false hwX hwY hj) hsHasN hsbHasN hoff hlt hs hj
  refine ((p_lt hidx h8kk).ite hMain hElse).of_eq fun x ↦ ?_
  dsimp only [aeipPremBitS3, c2f, vS3, pS3]; rw [isHorizGroupPair_def, isVertGroupPair_def]
  set idx := (ft x - aeipC5 (fN x)) / pS3
  by_cases h8 : idx < 8 * (4 * fN x) * (4 * fN x)
  · simp only [h8, decide_true, ↓reduceIte]
    refine ite_congr ?_ (fun _ ↦ ?_) (fun _ ↦ rfl)
    · by_cases hH : 4 * (4 * fN x) * (4 * fN x) ≤ idx <;>
        simp only [hH, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.decide_and, Bool.decide_or, Bool.or_assoc]
    · refine satBasePredHas_congr_arg ?_ ?_ ?_
      · by_cases hH : 4 * (4 * fN x) * (4 * fN x) ≤ idx
        · simp only [hH, decide_true, ↓reduceIte]
          by_cases hse0 : (idx - 4 * (4 * fN x) * (4 * fN x)) % 4 % 2 = 0 <;>
            simp only [hse0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [hH, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hse0 : idx % 4 % 2 = 0 <;>
            simp only [hse0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · by_cases hs2 : (if 4 * (4 * fN x) * (4 * fN x) ≤ idx then
          idx - 4 * (4 * fN x) * (4 * fN x) else idx) % 4 < 2 <;> simp [hs2]
      · by_cases hs2 : (if 4 * (4 * fN x) * (4 * fN x) ≤ idx then
          idx - 4 * (4 * fN x) * (4 * fN x) else idx) % 4 < 2 <;> simp [hs2]
  · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine satBasePredHas_congr_arg rfl ?_ ?_ <;>
      · by_cases hn : idx = 8 * (4 * fN x) * (4 * fN x) + 1 <;> simp [hn]

private def aeipPremBitS105 (N : ℕ) (isConst : Bool) (wX wY t s j : ℕ)
    (fH fV : ℕ → ℕ → Bool) : Bool :=
  let r2 := aeipR2 isConst wX wY; let r8 := aeipR8 N isConst wX wY
  let vS105 := satBaseVars isConst 105 114 17 47 7; let pS105 := satBasePrems 114 17 47 7
  let dt := t - aeipC6 N; let idx := dt / pS105; let lt := dt % pS105
  let block := idx / (2 * N ^ 4); let rem := idx % (2 * N ^ 4); let q := rem / 2
  let neg := rem % 2 = 1; let t0 := q / N ^ 3; let t1 := (q / N ^ 2) % N
  let t2 := (q / N) % N; let t3 := q % N
  let active : Bool := decide (t0 < N ∧ t1 < N ∧ t2 < N ∧ t3 < N) &&
    if block = 0 then !(decide (t0 = t1 ∧ t1 = t2 ∧ t2 = t3))
    else if block = 1 then !(decide (t1 = t2 ∧ t0 = t3) && fV t1 t0)
    else !(decide (t2 = t3 ∧ t0 = t1) && fH t2 t0)
  if active then
    let c4Has := fun z : ℕ ↦ decide (z ≠ 4 * t0 ∧ z ≠ 4 * t1 + 1 ∧ z ≠ 4 * t2 + 2 ∧ z ≠ 4 * t3 + 3)
    let sHas := if neg then aeipVFilter N isConst wX wY c4Has else fun _ ↦ false
    let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY c4Has
    let eHas := if block = 0 then aeipEHas isConst wX wY true false true false true
      else if block = 1 then aeipEHas isConst wX wY true false false true true
      else aeipEHas isConst wX wY false true true false true
    satBasePredHas isConst 105 114 17 47 7 (r2, 1) (r2 + 1, 1) eHas sHas sbHas
      (r8 + idx * vS105) lt s j
  else false

private lemma p_aeipPremBit_s105 {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fN fwX fwY ft fs fj : γ → ℕ} {fH fV : γ × (ℕ × ℕ) → Bool} (hN : CU ea fN) (hwX : CU ea fwX)
    (hwY : CU ea fwY) (ht : CU ea ft) (hs : CU ea fs) (hj : CU ea fj)
    (hfH : CB (encodeProdList ea (encodeProdList unaryUnit unaryUnit)) fH)
    (hfV : CB (encodeProdList ea (encodeProdList unaryUnit unaryUnit)) fV) :
    CB ea (fun x ↦ aeipPremBitS105 (fN x) isConst (fwX x) (fwY x) (ft x) (fs x) (fj x)
      (fun a b ↦ fH (x, (a, b))) (fun a b ↦ fV (x, (a, b)))) := by
  let pc := p_const (ea := ea) (eb := unaryUnit)
  let bF := p_const (ea := ea) (eb := encodeBool) false
  have hr2 := pAeipR2 isConst hwX hwY; have hr3 := pAeipR3 isConst hwX hwY
  have hr8 := pAeipR8 isConst hN hwX hwY
  let vS105 := satBaseVars isConst 105 114 17 47 7; let pS105 := satBasePrems 114 17 47 7
  have hdt := p_sub ht (pAeipC6 hN); have hidx := p_div hdt (pc pS105)
  have hlt := p_mod hdt (pc pS105); have hoff := p_add hr8 (p_mul hidx (pc vS105))
  have hN2 := p_mul hN hN; have hN3 := p_mul hN2 hN; have h2N4 := p_mul (pc 2) (p_mul hN2 hN2)
  have hblock := p_div hidx h2N4; have hrem := p_mod hidx h2N4; have hq := p_div hrem (pc 2)
  have hneg := p_eq (p_mod hrem (pc 2)) (pc 1); have ht0 := p_div hq hN3
  have ht1 := p_mod (p_div hq hN2) hN; have ht2 := p_mod (p_div hq hN) hN; have ht3 := p_mod hq hN
  have hIn := ((p_lt ht0 hN).and (p_lt ht1 hN)).and ((p_lt ht2 hN).and (p_lt ht3 hN))
  have hV10 := ((computableInPolyTime_id ea).prodMk (ht1.prodMk ht0)).comp hfV
  have hH20 := ((computableInPolyTime_id ea).prodMk (ht2.prodMk ht0)).comp hfH
  have hActive := hIn.and ((p_eq hblock (pc 0)).ite (((p_eq ht0 ht1).and (p_eq ht1 ht2)).and
    (p_eq ht2 ht3)).not ((p_eq hblock (pc 1)).ite (((p_eq ht1 ht2).and (p_eq ht0 ht3)).and hV10).not
      (((p_eq ht2 ht3).and (p_eq ht0 ht1)).and hH20).not))
  have hcoord := p_div (p_sub hj hr3) (pc 3)
  let c4f (x : γ) (z : ℕ) := let N := fN x; let q := (((ft x - aeipC6 N) / pS105) % (2 * N ^ 4)) / 2
    decide (z ≠ 4 * (q / N ^ 3) ∧ z ≠ 4 * ((q / N ^ 2) % N) + 1 ∧ z ≠ 4 * ((q / N) % N) + 2 ∧
      z ≠ 4 * (q % N) + 3)
  have hc4Ok : CB ea (fun x ↦ c4f x ((fj x - aeipR3 isConst (fwX x) (fwY x)) / 3)) :=
    ((((p_ne hcoord (p_mul (pc 4) ht0)).and (p_ne hcoord (p_add (p_mul (pc 4) ht1) (pc 1)))).and
      (p_ne hcoord (p_add (p_mul (pc 4) ht2) (pc 2)))).and
      (p_ne hcoord (p_add (p_mul (pc 4) ht3) (pc 3)))).of_eq fun x ↦ by
      have h4 : 2 * (fN x * fN x * (fN x * fN x)) = 2 * fN x ^ 4 := by ring
      have h3 : fN x * fN x * fN x = fN x ^ 3 := by ring
      have h2 : fN x * fN x = fN x ^ 2 := by ring
      dsimp only [c4f]; rw [h4, h3, h2]
      simp only [Bool.decide_and, Bool.and_assoc]
  have hsHas := hneg.ite (p_aeipVFilter isConst hN hwX hwY hc4Ok hj) bF
  have hsbHas := hneg.ite bF (p_aeipVbFilter isConst hN hwX hwY hc4Ok hj)
  have heHas := (p_eq hblock (pc 0)).ite (p_aeipEHas isConst true false true false true hwX hwY hj)
    ((p_eq hblock (pc 1)).ite (p_aeipEHas isConst true false false true true hwX hwY hj)
      (p_aeipEHas isConst false true true false true hwX hwY hj))
  refine (hActive.ite (p_satBasePredHas isConst 105 114 17 47 7 hr2 (pc 1) (p_add hr2 (pc 1)) (pc 1)
    heHas hsHas hsbHas hoff hlt hs hj) bF).of_eq fun x ↦ ?_
  dsimp only [aeipPremBitS105, c4f, vS105, pS105]
  have h2N4e : 2 * (fN x * fN x * (fN x * fN x)) = 2 * fN x ^ 4 := by ring
  have hN3e : fN x * fN x * fN x = fN x ^ 3 := by ring
  have hN2e : fN x * fN x = fN x ^ 2 := by ring
  rw [h2N4e, hN3e, hN2e]
  refine ite_congr ?_ (fun _ ↦ ?_) (fun _ ↦ rfl)
  · simp only [decide_eq_true_eq, Bool.decide_and, Bool.and_assoc, Function.comp_apply, id_eq]
    rw [h2N4e, hN3e, hN2e]
  · refine satBasePredHas_congr_arg ?_ ?_ ?_
    · set bl := ((ft x - aeipC6 (fN x)) / satBasePrems 114 17 47 7) / (2 * fN x ^ 4)
      by_cases hb0 : bl = 0
      · simp only [hb0, ↓reduceIte, decide_true]
      · by_cases hb1 : bl = 1 <;>
          simp only [hb0, hb1, Nat.one_ne_zero, ↓reduceIte, decide_true, decide_false,
            Bool.false_eq_true]
    · by_cases hn : (((ft x - aeipC6 (fN x)) / satBasePrems 114 17 47 7) %
          (2 * fN x ^ 4)) % 2 = 1 <;>
        simp only [hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases hn : (((ft x - aeipC6 (fN x)) / satBasePrems 114 17 47 7) %
          (2 * fN x ^ 4)) % 2 = 1 <;>
        simp only [hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma p_aeipPremBit {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} (isConst : Bool)
    {fD : γ → TilingSystem} {fN fwX fwY ft fs fj : γ → ℕ} {fH fV : γ × (ℕ × ℕ) → Bool}
    (hN : CU ea fN) (hwX : CU ea fwX) (hwY : CU ea fwY) (ht : CU ea ft) (hs : CU ea fs)
    (hj : CU ea fj) (hfH : CB (encodeProdList ea (encodeProdList unaryUnit unaryUnit)) fH)
    (hfV : CB (encodeProdList ea (encodeProdList unaryUnit unaryUnit)) fV)
    (hNeq : ∀ x, (fD x).numTiles = fN x)
    (hHeq : ∀ x a b (ha : a < (fD x).numTiles) (hb : b < (fD x).numTiles),
      fH (x, (a, b)) = (fD x).horiz ⟨a, ha⟩ ⟨b, hb⟩)
    (hVeq : ∀ x a b (ha : a < (fD x).numTiles) (hb : b < (fD x).numTiles),
      fV (x, (a, b)) = (fD x).vert ⟨a, ha⟩ ⟨b, hb⟩) :
    CB ea (fun x ↦ aeipPremBit (fD x) isConst (fwX x) (fwY x) (ft x) (fs x) (fj x)) := by
  refine ((p_lt ht (pAeipC2 hN)).ite (p_aeipPremBit_mid isConst hN hwX hwY ht hs hj)
    ((p_lt ht (pAeipC5 hN)).ite (p_aeipPremBit_uf2 isConst hN hwX hwY ht hs hj)
    ((p_lt ht (pAeipC6 hN)).ite (p_aeipPremBit_s3 isConst hN hwX hwY ht hs hj)
      (p_aeipPremBit_s105 isConst hN hwX hwY ht hs hj hfH hfV)))).of_eq fun x ↦ ?_
  simp only [aeipPremBit_def]; have hDx_eq := hNeq x; rcases hDx : fD x with ⟨M, H, V⟩
  rw [hDx] at hDx_eq; have hMN : M = fN x := hDx_eq
  by_cases h1 : ft x < aeipC2 M
  · have h1' := h1; dsimp only [aeipC2] at h1'; simp only [← hMN, h1, h1', decide_true,
    ↓reduceIte]; rfl
  · have h1' := h1; dsimp only [aeipC2] at h1'
    have hlt49 : ¬ ft x < 49 := by omega
    have hne49 : ft x ≠ 49 := by omega
    have hne50 : ft x ≠ 50 := by omega
    have hne51 : ft x ≠ 51 := by omega
    have hne52 : ft x ≠ 52 := by omega
    have hne53 : ft x ≠ 53 := by omega
    have hltc1 : ¬ ft x < 54 + 2 * (4 * M + 1) := by omega
    by_cases h2 : ft x < aeipC5 M
    · have h2' := h2; dsimp only [aeipC5, aeipC4, aeipC3, aeipC2] at h2'
      simp only [← hMN, h1, h2, hlt49, hne49, hne50, hne51, hne52, hne53, hltc1, h1', h2',
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · have h2' := h2; dsimp only [aeipC5, aeipC4, aeipC3, aeipC2] at h2'
      have hltc3 : ¬ ft x < 54 + 2 * (4 * M + 1) + 2 * (4 * M) * (4 * M) +
          (4 * M + 4) * unifKPrems 1 2 3 2 := by omega
      have hltc4 : ¬ ft x < 54 + 2 * (4 * M + 1) + 2 * (4 * M) * (4 * M) +
          (4 * M + 4) * unifKPrems 1 2 3 2 + 2 * (4 * M + 1) * flipPrems := by omega
      by_cases h3 : ft x < aeipC6 M
      · have h3' := h3; dsimp only [aeipC6, aeipC5, aeipC4, aeipC3, aeipC2] at h3'
        simp only [← hMN, h1, h2, h3, hlt49, hne49, hne50, hne51, hne52, hne53, hltc1, h1',
          hltc3, hltc4, h2', h3', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      · have h3' := h3; dsimp only [aeipC6, aeipC5, aeipC4, aeipC3, aeipC2] at h3'
        simp only [← hMN, h1, h2, h3, hlt49, hne49, hne50, hne51, hne52, hne53, hltc1, h1',
          hltc3, hltc4, h2', h3', decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [aeipPremBitS105, aeipR8, aeipR7, aeipR6, aeipR5, aeipR4, aeipR3, aeipR2]
        have hC6 : aeipC6 M = 54 + 2 * (4 * M + 1) + 2 * (4 * M) * (4 * M) +
            (4 * M + 4) * unifKPrems 1 2 3 2 + 2 * (4 * M + 1) * flipPrems +
            4 * satBasePrems 1 2 3 2 + (8 * (4 * M) * (4 * M) + 2) * satBasePrems 3 2 5 3 := rfl
        rw [← hC6]; set pS := satBasePrems 114 17 47 7; set idx := (ft x - aeipC6 M) / pS
        set q := (idx % (2 * M ^ 4)) / 2; set block := idx / (2 * M ^ 4)
        by_cases hIn : q / M ^ 3 < M ∧ (q / M ^ 2) % M < M ∧ (q / M) % M < M ∧ q % M < M
        · obtain ⟨ht0, ht1, ht2, ht3⟩ := hIn
          simp only [ht0, ht1, ht2, ht3, ↓reduceDIte, and_self, decide_true, Bool.true_and]
          have hDh : ∀ {D : TilingSystem} (h : D = ⟨M, H, V⟩) {a b} {ha : a < D.numTiles}
              {hb : b < D.numTiles} {ha' : a < M} {hb' : b < M},
              D.horiz ⟨a, ha⟩ ⟨b, hb⟩ = H ⟨a, ha'⟩ ⟨b, hb'⟩ := by rintro _ rfl _ _ _ _ _ _; rfl
          have hDv : ∀ {D : TilingSystem} (h : D = ⟨M, H, V⟩) {a b} {ha : a < D.numTiles}
              {hb : b < D.numTiles} {ha' : a < M} {hb' : b < M},
              D.vert ⟨a, ha⟩ ⟨b, hb⟩ = V ⟨a, ha'⟩ ⟨b, hb'⟩ := by rintro _ rfl _ _ _ _ _ _; rfl
          have hHe : fH (x, ((q / M) % M, q / M ^ 3)) = H ⟨_, ht2⟩ ⟨_, ht0⟩ :=
            (hHeq x _ _ (lt_of_lt_of_eq (lt_of_lt_of_eq ht2 hMN) (hNeq x).symm)
              (lt_of_lt_of_eq (lt_of_lt_of_eq ht0 hMN) (hNeq x).symm)).trans (hDh hDx)
          have hVe : fV (x, ((q / M ^ 2) % M, q / M ^ 3)) = V ⟨_, ht1⟩ ⟨_, ht0⟩ :=
            (hVeq x _ _ (lt_of_lt_of_eq (lt_of_lt_of_eq ht1 hMN) (hNeq x).symm)
              (lt_of_lt_of_eq (lt_of_lt_of_eq ht0 hMN) (hNeq x).symm)).trans (hDv hDx)
          by_cases hb0 : block = 0
          · simp only [hb0, ↓reduceIte, inD11Quad_def, Fin.ext_iff]
          · by_cases hb1 : block = 1
            · simp only [hb1, Nat.one_ne_zero, ↓reduceIte, inD12Quad_def, Fin.ext_iff, hVe,
                Bool.decide_and, Bool.decide_eq_true, Bool.and_assoc]
            · simp only [hb0, hb1, ↓reduceIte, inD21Quad_def, Fin.ext_iff, hHe, Bool.decide_and,
                Bool.decide_eq_true, Bool.and_assoc]
        · have hF2 : (if h0 : q / M ^ 3 < M then if h1 : (q / M ^ 2) % M < M then
              if h2 : (q / M) % M < M then if h3 : q % M < M then
                if block = 0 then !inD11Quad ⟨M, H, V⟩ ⟨_, h0⟩ ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
                else if block = 1 then !inD12Quad ⟨M, H, V⟩ ⟨_, h0⟩ ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
                else !inD21Quad ⟨M, H, V⟩ ⟨_, h0⟩ ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
              else false else false else false else false) = false := by
            by_cases h0 : q / M ^ 3 < M
            · by_cases h1'' : (q / M ^ 2) % M < M
              · by_cases h2'' : (q / M) % M < M
                · simp only [h0, h1'', h2'', show ¬ q % M < M from fun h ↦ hIn ⟨h0, h1'', h2'', h⟩,
                    ↓reduceDIte]
                · simp only [h0, h1'', h2'', ↓reduceDIte]
              · simp only [h0, h1'', ↓reduceDIte]
            · simp only [h0, ↓reduceDIte]
          rw [hF2]; simp only [decide_eq_false hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

lemma computableInPolyTime_compileAEIP_gen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (isConst : Bool) {fD : α → TilingSystem}
    {ftTile : ∀ x, Fin (fD x).numTiles} {fm fn fN ftIdx fwX fwY : α → ℕ}
    {fH fV : α × (ℕ × ℕ) → Bool} {fBound : α × ℕ → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (htIdx : ComputableInPolyTime ea unaryUnit ftIdx)
    (hwX : ComputableInPolyTime ea unaryUnit fwX) (hwY : ComputableInPolyTime ea unaryUnit fwY)
    (hfH : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool fH)
    (hfV : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool fV)
    (hfBound : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat fBound)
    (hNeq : ∀ x, (fD x).numTiles = fN x) (htEq : ∀ x, (ftTile x).1 = ftIdx x)
    (hHeq : ∀ x (a b : ℕ) (ha : a < (fD x).numTiles) (hb : b < (fD x).numTiles),
      fH (x, (a, b)) = (fD x).horiz ⟨a, ha⟩ ⟨b, hb⟩)
    (hVeq : ∀ x (a b : ℕ) (ha : a < (fD x).numTiles) (hb : b < (fD x).numTiles),
      fV (x, (a, b)) = (fD x).vert ⟨a, ha⟩ ⟨b, hb⟩)
    (hBeq : ∀ x j, j < aeipNumVars (fN x) isConst (fwX x) (fwY x) →
      fBound (x, j) = aeipBoundAt (fN x) (fm x) (fn x) isConst (fwX x) (fwY x) j) :
    ComputableInPolyTime ea encodeBoundedCIInst (fun x ↦
      compileAEIP (fD x) (ftTile x) (fm x) (fn x) isConst (fwX x) (fwY x)) := by
  have hnp := p_aeipNumPrems hN; have hnv := p_aeipNumVars isConst hN hwX hwY
  have h3nv := p_mul (p_const 3) hnv
  have hConcl := h3nv.build_bool_list (p_aeipConclBit isConst (p_fst.comp hN) (p_fst.comp htIdx)
    (p_fst.comp hwX) (p_fst.comp hwY) (p_div p_snd (p_fst.comp hnv)) (p_mod p_snd (p_fst.comp hnv)))
  have hPremBit : CB (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      (fun r : (α × ℕ) × ℕ ↦ aeipPremBit (fD r.1.1) isConst (fwX r.1.1)
        (fwY r.1.1) r.1.2 (r.2 / aeipNumVars (fN r.1.1) isConst (fwX r.1.1) (fwY r.1.1))
        (r.2 % aeipNumVars (fN r.1.1) isConst (fwX r.1.1) (fwY r.1.1))) :=
    p_aeipPremBit isConst ((p_fst.comp p_fst).comp hN) ((p_fst.comp p_fst).comp hwX)
      ((p_fst.comp p_fst).comp hwY) (p_fst.comp p_snd)
      (p_div p_snd ((p_fst.comp p_fst).comp hnv)) (p_mod p_snd ((p_fst.comp p_fst).comp hnv))
      (((p_fst.comp (p_fst.comp p_fst)).prodMk p_snd).comp hfH)
      (((p_fst.comp (p_fst.comp p_fst)).prodMk p_snd).comp hfV)
      (fun r ↦ hNeq r.1.1) (fun r ↦ hHeq r.1.1) (fun r ↦ hVeq r.1.1)
  have hPrems := hnp.build_flatMap_bool ((p_fst.comp h3nv).build_bool_list hPremBit)
  have hBnds := (hnv.build_binaryNatList hfBound).comp
    ((computableInPolyTime_id id).reencode fun _ ↦ rfl)
  refine reencode_target (p_app (p_app (p_app (p_app (p_app (p_app
    (p_rep hnp (p_const true)) (p_const [false])) (p_rep hnv (p_const true)))
    (p_const [false])) hPrems) hConcl) hBnds) fun x ↦ ?_
  rw [encodeBoundedCIInst_def]; set C := compileAEIP (fD x) (ftTile x) (fm x) (fn x) isConst
    (fwX x) (fwY x)
  have hfv : ∀ M, (List.finRange M).map Fin.val = List.range M := fun M ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hnpEq : aeipNumPrems (fN x) = C.numPremises := congrArg aeipNumPrems (hNeq x).symm
  have hfin : (List.finRange (aeipNumPrems (fN x))).flatMap (fun i ↦
      encodeCITriple (C.premises ⟨i.1, lt_of_lt_of_eq i.2 hnpEq⟩)) =
      (List.finRange C.numPremises).flatMap fun i ↦ encodeCITriple (C.premises i) := by
    have hf : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (Q : Fin m₂ → List Bool),
        (List.finRange m₁).flatMap (fun i ↦ Q ⟨i.1, hm ▸ i.2⟩) =
          (List.finRange m₂).flatMap Q := fun _ _ hm _ ↦ by subst hm; rfl
    exact hf _ _ hnpEq (fun i ↦ encodeCITriple (C.premises i))
  have hp : ∀ i : Fin (aeipNumPrems (fN x)),
      encodeCITriple (C.premises ⟨i.1, lt_of_lt_of_eq i.2 hnpEq⟩) =
        (List.range (3 * aeipNumVars (fN x) isConst (fwX x) (fwY x))).map fun c ↦
          aeipPremBit (fD x) isConst (fwX x) (fwY x) i.1
            (c / aeipNumVars (fN x) isConst (fwX x) (fwY x))
            (c % aeipNumVars (fN x) isConst (fwX x) (fwY x)) := fun i ↦
    (encodeCITriple_compileAEIP_premise (fD x) (ftTile x) (fm x) (fn x) isConst (fwX x) (fwY x)
      ⟨i.1, lt_of_lt_of_eq i.2 hnpEq⟩).trans (by simp only [hNeq x])
  have hPremEq : ((List.finRange C.numPremises).flatMap fun i ↦ encodeCITriple (C.premises i)) =
      (List.range (aeipNumPrems (fN x))).flatMap fun t ↦
        (List.range (3 * aeipNumVars (fN x) isConst (fwX x) (fwY x))).map fun c ↦
          aeipPremBit (fD x) isConst (fwX x) (fwY x) t
            (c / aeipNumVars (fN x) isConst (fwX x) (fwY x))
            (c % aeipNumVars (fN x) isConst (fwX x) (fwY x)) := by
    rw [← hfin, List.flatMap_congr fun i _ ↦ hp i, ← hfv (aeipNumPrems (fN x)), List.flatMap_map]
  have hConclEq : encodeCITriple C.conclusion =
      (List.range (3 * aeipNumVars (fN x) isConst (fwX x) (fwY x))).map fun c ↦
        aeipConclBit (fN x) (ftIdx x) isConst (fwX x) (fwY x)
          (c / aeipNumVars (fN x) isConst (fwX x) (fwY x))
          (c % aeipNumVars (fN x) isConst (fwX x) (fwY x)) := by
    simpa [C, hNeq x, htEq x] using encodeCITriple_compileAEIP_conclusion (fD x) (ftTile x)
      (fm x) (fn x) isConst (fwX x) (fwY x)
  have hBndsEq : (List.finRange C.numVars).map (fun j ↦ C.bounds j) =
      (List.range (aeipNumVars (fN x) isConst (fwX x) (fwY x))).map fun j ↦ fBound (x, j) := by
    change (List.finRange (aeipNumVars (fD x).numTiles isConst (fwX x) (fwY x))).map
      (fun j ↦ aeipBoundAt (fD x).numTiles (fm x) (fn x) isConst (fwX x) (fwY x) j.1) = _
    rw [hNeq x, ← hfv (aeipNumVars (fN x) isConst (fwX x) (fwY x)), List.map_map]
    exact List.map_congr_left fun j _ ↦ (hBeq x j.1 j.2).symm
  have hNpEq : C.numPremises = aeipNumPrems (fN x) := hnpEq.symm
  have hNvEq : C.numVars = aeipNumVars (fN x) isConst (fwX x) (fwY x) := by
    change aeipNumVars (fD x).numTiles isConst (fwX x) (fwY x) = _; rw [hNeq x]
  rw [hPremEq, hConclEq, hBndsEq, hNpEq, hNvEq]; simp only [Function.comp_apply, List.append_assoc]

lemma computableInPolyTime_compileAEIP_const {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fD : α → TilingSystem} {ftTile : ∀ x, Fin (fD x).numTiles}
    {fm fn fN ftIdx fwX fwY : α → ℕ} {fH fV : α × (ℕ × ℕ) → Bool}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (htIdx : ComputableInPolyTime ea unaryUnit ftIdx)
    (hwX : ComputableInPolyTime ea unaryUnit fwX) (hwY : ComputableInPolyTime ea unaryUnit fwY)
    (hfH : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool fH)
    (hfV : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool fV)
    (hNeq : ∀ x, (fD x).numTiles = fN x) (htEq : ∀ x, (ftTile x).1 = ftIdx x)
    (hHeq : ∀ x (a b : ℕ) (ha : a < (fD x).numTiles) (hb : b < (fD x).numTiles),
      fH (x, (a, b)) = (fD x).horiz ⟨a, ha⟩ ⟨b, hb⟩)
    (hVeq : ∀ x (a b : ℕ) (ha : a < (fD x).numTiles) (hb : b < (fD x).numTiles),
      fV (x, (a, b)) = (fD x).vert ⟨a, ha⟩ ⟨b, hb⟩) :
    ComputableInPolyTime ea encodeBoundedCIInst (fun x ↦
      compileAEIP (fD x) (ftTile x) (fm x) (fn x) true (fwX x) (fwY x)) :=
  computableInPolyTime_compileAEIP_gen true hN htIdx hwX hwY hfH hfV
    (computableInPolyTime_const _ encodeBinaryNat 2) hNeq htEq hHeq hVeq
    (fun _ _ _ ↦ by rw [aeipBoundAt_def]; rfl)

end GadgetPolyTime

end Papers.arxiv_2408_02550
