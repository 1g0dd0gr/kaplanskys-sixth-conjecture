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

public import LeanK6.ColoredSpheres.Cabling.Chambers
public import LeanK6.Rigidity.PeriodMaps.CentralComparisons

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000

/-! §§4.2–4.4. The loops of the four-pointed sphere on the uncut word.
A marking rotation is the inverse twist on the list of that mark, and the
two inertia loops are the bare twists about ab and bc. With the trivial
coefficients this completes the comparisons of the central rows. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open Harmonic

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type*} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)

/-- An ordered motion read along the arrival path acts as its braid. -/
theorem DiskLaw.read_at (c : Disk p.length) (x : Motion p.length) (g : colored p)
    (hg : g.val = c * (x.1.val * c⁻¹)) :
    u.T (D.at c (QuotientGroup.mk' _ x)) = u.T (law.push g) :=
  D.read (conjPure c x.1) (moveFrames c x.2) g (by rw [hg,← mul_assoc]; rfl)

variable {h : Theory} {M : TwistedSpheres h r} (K : RealChambers M)
  (sem : Semisimple (u.T.comp D.disk))

theorem central_loop (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) (x : Four.Framed r) :
    ((centralRows D K sem).b i).f x =
      D.at ((centralRows D K sem).anchor i hi).braid (wordBand 3 hi (fourGroup r x)) :=
  (rowAt_spec D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem hi).loop x

/-- §4.2. A marking rotation is the inverse twist on its list. -/
theorem frame_word (c : Disk p.length) {i : (pieces C T 3).index} (hi : hits C T 3 (tally p) i)
    (j : Fin 4) :
    D.at c (wordBand 3 hi (fourTurn r j)) =
      D.at c (QuotientGroup.mk' _
        (geoMotion p.length (cut C T 3 i j.val) (cut C T 3 i (j.val+1)))⁻¹) := by
  rw [fourTurn,map_inv]
  split_ifs with hj
  · rw [map_inv,map_inv,wordBand_geo hi (by omega) le_rfl,hj,cut_zero,word_last hi,map_inv]
    exact congrArg _ (D.at_complement c (word_le hi 3 (by omega)))
  · rw [map_inv,map_inv,wordBand_geo hi (by omega) (by omega),map_inv]
    rfl

theorem spin_word (i : (pieces C T 3).index) (j : ℕ) (hj : j ≤ 3) (n : ℕ) :
    spinWord C T 3 i j n =
      ((geoMotion n (cut C T 3 i j) (cut C T 3 i (j+1)))⁻¹ : Motion n).1.val := by
  obtain ⟨h₁,h₂⟩ := slot_cut C T 3 i j hj
  change (twist n _ _)⁻¹ = (twist n _ (_-_))⁻¹
  rw [h₁,← h₂,Nat.add_sub_cancel_left]

/-- The bare twist about the lists between the cuts a, b and c. -/
def bare (n a b c : ℕ) : Motion n :=
  geoMotion n a c * (geoMotion n a b)⁻¹ * (geoMotion n b c)⁻¹

theorem bare_word (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    barePair n a (b-a) (c-b) = (bare n a b c).1.val := by
  change twist n a (b-a+(c-b)) * (twist n (a+(b-a)) (c-b))⁻¹ * (twist n a (b-a))⁻¹ =
    twist n a (c-a) * (twist n a (b-a))⁻¹ * (twist n b (c-b))⁻¹
  have d := LeanK6.ColoredSpheres.Braid.DiskBraids.disjoint (m := n) (l := a) (t := b-a) (i := b)
    (j := c-b) (by omega)
  rw [show b-a+(c-b) = c-a by omega,show a+(b-a) = b by omega,mul_assoc,mul_assoc,
    d.inv_inv.eq]

/-- §4.2. The two inertia loops of the four-pointed sphere. -/
theorem turn_word (c : Disk p.length) {i : (pieces C T 3).index} (hi : hits C T 3 (tally p) i)
    (s : Bool) :
    D.at c (wordBand 3 hi (fourGroup r (peripheral r (MonoidHom.id (Four.Framed r)) s))) =
      D.at c (QuotientGroup.mk' _ (if s then
        bare p.length (cut C T 3 i 0) (cut C T 3 i 1) (cut C T 3 i 2)
        else bare p.length (cut C T 3 i 1) (cut C T 3 i 2) (cut C T 3 i 3))) := by
  apply congrArg
  cases s with
  | true =>
    change wordBand 3 hi (fourGroup r (Four.one r)) = _
    rw [four_one,map_mul,map_mul,map_inv,map_inv,wordBand_geo hi (by omega) (by omega),
      wordBand_geo hi (by omega) (by omega),wordBand_geo hi (by omega) (by omega)]
    rfl
  | false =>
    change wordBand 3 hi (fourGroup r (Four.zero r)) = _
    rw [four_zero,map_mul,map_mul,map_inv,map_inv,wordBand_geo hi (by omega) (by omega),
      wordBand_geo hi (by omega) (by omega),wordBand_geo hi (by omega) (by omega)]
    rfl

/-- §4.4. The canonical form of a flat constant section. -/
theorem centralScalar : ScalarNaturality (centralRows D K sem).rows := by
  intro i hi z _
  have A := rowAt_spec D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem hi
  have := fiber_finite (C := C) (T := T) (p := p) 3 hi
  refine ⟨h.lift (M.str 3 (by omega)) (fourGroup r).symm.toMonoidHom K.chamber (K.chamber 0) 1,?_⟩
  change SumNatural (rowAt D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) i).L _
  rw [A.form]
  exact h.lift_natural _ _ _ _ _ _ A.semi semisimple_scalar

variable [Fintype ι]

/-- §§4.2–4.4. The frame rotations and the inertia loops of every row. -/
theorem centralPaths : GeneratorPaths (centralRows D K sem) where
  frame := by
    intro a b c l hi j g hg
    rw [central_loop D K sem (a,b,c,l) hi,four_rotation,frame_word D _ hi j]
    refine D.read_at _ _ g ?_
    rw [hg,spin_word (a,b,c,l) j.val (by omega)]
  turn := by
    intro a b c l hi s g hg
    rw [central_loop D K sem (a,b,c,l) hi,turn_word D _ hi s]
    refine D.read_at _ _ g ?_
    rw [hg]
    have c₁ : cut C T 3 (a,b,c,l) 1 = a.length := Nat.add_zero _
    have c₂ : cut C T 3 (a,b,c,l) 2 = a.length+b.length := rfl
    have c₃ : cut C T 3 (a,b,c,l) 3 = a.length+b.length+c.length := (Nat.add_assoc _ _ _).symm
    have w : centralPair a b c s p.length = ((if s then
        bare p.length (cut C T 3 (a,b,c,l) 0) (cut C T 3 (a,b,c,l) 1) (cut C T 3 (a,b,c,l) 2)
        else bare p.length (cut C T 3 (a,b,c,l) 1) (cut C T 3 (a,b,c,l) 2)
          (cut C T 3 (a,b,c,l) 3) : Motion p.length)).1.val := by
      cases s with
      | true =>
        change barePair p.length 0 a.length b.length = (bare p.length _ _ _).1.val
        rw [cut_zero,c₁,c₂,← bare_word _ _ _ _ (by omega) (by omega),Nat.sub_zero,
          Nat.add_sub_cancel_left]
      | false =>
        change barePair p.length a.length b.length c.length = (bare p.length _ _ _).1.val
        rw [c₁,c₂,c₃,← bare_word _ _ _ _ (by omega) (by omega),Nat.add_sub_cancel_left,
          Nat.add_sub_cancel_left]
    rw [w]

/-- §§4.2–4.4. All comparisons of the four- and five-pointed rows. -/
def centralComparisons : CentralComparisons (centralRows D K sem) (fiveRows D K sem) where
  scalar := centralScalar D K sem
  generators := centralPaths D K sem
  rotation i hi := centralRotation D K sem i hi
  edge i hi b := centralSides D K sem i hi b

end LeanK6.PeriodMaps.Family
end
