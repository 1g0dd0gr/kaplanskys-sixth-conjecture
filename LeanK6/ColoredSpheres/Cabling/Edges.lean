/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.ColoredSpheres.Cabling.Rows
public import LeanK6.Rigidity.PeriodMaps.TrackEdge

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000

/-! §§4.2–4.3. The comparison of the rows along algebraic maps of the
central spheres: the marking rotation of the four-pointed sphere and the
five clutchings of the five-pointed sphere. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open Harmonic

section Words
variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
local notation "P" => pieces C T

theorem cut_allBut (m : ℕ) (i : (P (m+1)).index) (j : ℕ) (hj : j ≤ m+1) :
    cut C T m (RibbonOperators.allBut C T m i) j = cut C T (m+1) i j := by
  induction m generalizing j with
  | zero =>
    rcases Nat.eq_zero_or_pos j with rfl|h
    · rfl
    · obtain rfl : j = 1 := by omega
      exact (Nat.add_zero _).symm
  | succ m ih =>
    cases j with
    | zero => rfl
    | succ j => exact congrArg (_+·) (ih i.2 j (by omega))

/-- The cuts after the last list is moved to the front. -/
theorem cut_shift (m : ℕ) (i : (P (m+1)).index) (j : ℕ) (hj : j ≤ m+1) :
    cut C T (m+1) (RibbonOperators.shiftRows C T m i) (j+1) =
      (RibbonOperators.finalRow C T m i).length + cut C T (m+1) i j :=
  congrArg (_+·) (cut_allBut C T m i j hj)

/-- The cuts after the lists l and l+1 are joined. -/
theorem cut_adj (m : ℕ) (i : (P (m+1)).index) (l : ℕ) (hl : l ≤ m) (j : ℕ) (hj : j ≤ m+1) :
    cut C T m (RibbonOperators.adjIndex C T m i l) j = cut C T (m+1) i (skip (l+1) j) := by
  induction m generalizing l j with
  | zero =>
    obtain rfl : l = 0 := by omega
    rcases Nat.eq_zero_or_pos j with rfl|h
    · rfl
    · obtain rfl : j = 1 := by omega
      exact List.length_append
  | succ m ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases l with
      | zero =>
        change ((show List ι from i.1) ++ (show List ι from i.2.1)).length + cut C T m i.2.2 j =
          (show List ι from i.1).length + ((show List ι from i.2.1).length + cut C T m i.2.2 j)
        rw [List.length_append,Nat.add_assoc]
      | succ l =>
        have e : skip (l+1+1) (j+1) = skip (l+1) j + 1 := by
          unfold skip
          split_ifs <;> omega
        rw [e]
        exact congrArg (_+·) (ih i.2 l (by omega) j (by omega))

theorem cut_mono (m : ℕ) (i : (P m).index) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m+1) :
    cut C T m i a ≤ cut C T m i b := by
  induction m generalizing a b with
  | zero =>
    change (if a = 0 then 0 else _) ≤ if b = 0 then 0 else _
    split_ifs <;> omega
  | succ m ih =>
    cases a with
    | zero => rw [cut_zero]; exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact Nat.add_le_add_left (ih i.2 (by omega) (by omega)) _

end Words

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type*} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)

/-- The exchange of the last list with the others, on the twists about
consecutive lists. -/
theorem rotation_geo (m : ℕ) {i : (pieces C T (m+1)).index} (hi : hits C T (m+1) (tally p) i)
    {v : Disk p.length} (hv : RotationTrack C T m i p.length v) {x y : ℕ} (hxy : x < y)
    (hy : y ≤ m+1) :
    conjDisk r v (wordBand (m+1) hi (geo r (m+1) x y)) =
      geo r p.length (cut C T (m+1) (RibbonOperators.shiftRows C T m i) (x+1))
        (cut C T (m+1) (RibbonOperators.shiftRows C T m i) (y+1)) := by
  rw [wordBand,band_geo _ hxy hy,cut_shift C T m i x (by omega),cut_shift C T m i y hy]
  refine pass_front hv (cut_mono C T (m+1) i hxy.le (by omega)) ?_
  have e := cut_last C T m (RibbonOperators.allBut C T m i)
  rw [cut_allBut C T m i (m+1) le_rfl] at e
  rw [← e]
  exact cut_mono C T (m+1) i hy (by omega)

/-- §4.2. Naming the outer mark first turns the twists of the four marks
into those of the rotated marking. -/
theorem DiskLaw.turn (c : Disk p.length) (κ : ℕ → ℕ) (κ₀ : κ 0 = 0) (κ₄ : κ 4 = p.length)
    (mono : ∀ x, x ≤ 4 → κ x ≤ p.length) (F : Twisted 3 r →* G)
    (hF : ∀ x y, x < y → y ≤ 3 → F (geo r 3 x y) = D.at c (geo r p.length (κ (x+1)) (κ (y+1))))
    (x y : ℕ) (hxy : x < y) (hy : y ≤ 3) :
    F (turnFour r (geo r 3 x y)) = D.at c (geo r p.length (κ x) (κ y)) := by
  have out (y : ℕ) (hy : y < 3) : F (geo r 3 y 3) = D.at c (geo r p.length (κ 0) (κ (y+1))) := by
    rw [hF y 3 hy le_rfl,κ₄,κ₀,D.at_complement c (mono _ (by omega))]
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
        (x = 2 ∧ y = 3) := by omega
  · rw [turn_first]; exact out 0 (by omega)
  · rw [turn_left]; exact out 1 (by omega)
  · rw [turn_outer]; exact out 2 (by omega)
  · rw [turn_second]; exact hF 0 1 (by omega) (by omega)
  · rw [turn_right]; exact hF 0 2 (by omega) (by omega)
  · rw [turn_third]; exact hF 1 2 (by omega) (by omega)

section Edge
variable {h : Theory} (M : TwistedSpheres h r) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
  {H L X Y : Type} [Group H] [Group L] [TopologicalSpace X] [TopologicalSpace Y]
  (φ : H ≃* Twisted m r) (γ : X → M.X m) (x₀ : M.X m)
  (φ' : L ≃* Twisted n r) (γ' : Y → M.X n) (y₀ : M.X n)
  (sem : Semisimple (u.T.comp D.disk))
  {i : (pieces C T m).index} {j : (pieces C T n).index}
  (hi : hits C T m (tally p) i) (hj : hits C T n (tally p) j)

/-- §4.2. Naturality along an algebraic map of the central spheres. -/
def wordEdge (f : Cover.Map (M.cover m) (M.cover n)) (hf : h.Alg (M.str m hm) (M.str n hn) f)
    (shape : Disk p.length → Prop) {x x' : X} {y y' : Y} (s : Path x x') (t : Path y y')
    (key : ∀ v, shape v → ∀ d g,
      D.at d (conjDisk r v (wordBand n hj (f.hom g))) = D.at d (wordBand m hi g))
    (path : ∀ z, f.map (γ (s z)) = γ' (t z)) :
    TrackEdge (wordRows D M m hm φ γ x₀ sem) (wordRows D M n hn φ' γ' y₀ sem) i j hi hj shape s t :=
  let π : H →* L := φ'.symm.toMonoidHom.comp (f.hom.comp φ.toMonoidHom)
  have hom : φ'.symm.toMonoidHom.comp f.hom = π.comp φ.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro g
    change φ'.symm (f.hom g) = φ'.symm (f.hom (φ (φ.symm g)))
    rw [φ.apply_symm_apply]
  have Ai := rowAt_spec D M m hm φ γ x₀ sem hi
  have Aj := rowAt_spec D M n hn φ' γ' y₀ sem hj
  have fi := fiber_finite (C := C) (T := T) (p := p) m hi
  have fj := fiber_finite (C := C) (T := T) (p := p) n hj
  have ss : Semisimple (((rowAt D M n hn φ' γ' y₀ j).b.T.comp π).comp φ.symm.toMonoidHom) := by
    rw [MonoidHom.comp_assoc,← hom,← MonoidHom.comp_assoc]
    exact h.semisimple hf _ Aj.semi
  { π := π
    cylinder := by
      intro v hv g hg x
      change (rowAt D M n hn φ' γ' y₀ j).b.f (π x) * _ = _ * (rowAt D M m hm φ γ x₀ i).b.f x
      rw [Ai.loop,Aj.loop]
      refine D.cylinder ((wordBand m hi).comp φ.toMonoidHom) ((wordBand n hj).comp φ'.toMonoidHom) π
        (fun d x => ?_) g hg x
      have e : φ' (π x) = f.hom (φ x) := φ'.apply_symm_apply _
      change D.at d (conjDisk r v (wordBand n hj (φ' (π x)))) = _
      rw [e]
      exact key v hv d (φ x)
    lift := h.lift (M.str m hm) φ.symm.toMonoidHom γ x₀ ((rowAt D M n hn φ' γ' y₀ j).b.T.comp π)
    natural := by
      change SumNatural (rowAt D M m hm φ γ x₀ i).L _
      rw [Ai.form]
      exact h.lift_natural (M.str m hm) φ.symm.toMonoidHom γ x₀ _ _ Ai.semi ss
    pullback := by
      intro c z w
      change _ = (rowAt D M n hn φ' γ' y₀ j).L c (t z) - (rowAt D M n hn φ' γ' y₀ j).L c (t w)
      rw [Aj.form]
      exact h.lift_pull (M.str m hm) φ.symm.toMonoidHom γ x₀ φ'.symm.toMonoidHom γ' y₀ π f hf hom _
        Aj.semi c (path z) (path w) }

end Edge
end LeanK6.PeriodMaps.Family
end
