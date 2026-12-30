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
public import LeanK6.LinkInvariants.GeneralPosition.Tests

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

def Move.anchor : Move V → V
  | .birth _ i _ | .death _ i _ | .pass _ i _ | .cross i _ _ => i

def Move.heightAt (σ : Equiv.Perm V) (x y : V → ℝ) : Move V → ℝ
  | .birth v .. | .death v .. | .pass v .. => y v
  | .cross i j _ =>
    -(edgeAt σ x y i 0 - edgeAt σ x y j 0) / (edgeSlope σ x y i - edgeSlope σ x y j)

def reheight (σ : Equiv.Perm V) (x y : V → ℝ) (e : Event V) : Event V :=
  ⟨e.move.heightAt σ x y,e.left,e.right,e.move⟩

variable {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ} {i j : V} {t u c : ℝ}
  {m : Move V} {e : Event V} {es : List (Event V)} {L R : List V}

theorem Move.anchor_mem (m : Move V) : m.anchor ∈ m.src ∨ m.anchor ∈ m.tgt := by
  cases m <;> simp [Move.anchor,Move.src,Move.tgt]

theorem AtMove.matched (a : AtMove σ x y z t m) (r : Regular x y) (s : NoShort σ)
    (X Y : V → ℝ) : Matched x y X Y t (m.heightAt σ X Y) := by
  cases a with
  | birth v _ _ yt | death v _ _ yt | pass v _ _ yt => exact ⟨.inl v,yt,rfl⟩
  | cross i j _ H => exact ⟨.inr (H.pairing r s),(H.level r s).symm,rfl⟩

theorem Signs.action (S : Signs σ x y z X Y Z) (D : DepthSeparated σ x y z)
    (a : AtMove σ x y z t m) : AtMove σ X Y Z (m.heightAt σ X Y) m := by
  have h := a.matched S.source S.noShort X Y
  cases a with
  | birth v i j _ inc hi hj ord =>
    exact .birth v i j rfl inc ((S.above h _).mp hi) ((S.above h _).mp hj) (S.slope _ _ ord)
  | death v i j _ inc hi hj ord =>
    exact .death v i j rfl inc ((S.below h _).mp hi) ((S.below h _).mp hj) (S.slope _ _ ord)
  | pass v i j _ inc hi hj =>
    exact .pass v i j rfl inc ((S.below h _).mp hi) ((S.above h _).mp hj)
  | cross i j over H ord ho =>
    exact .cross i j over (S.hit h H) (S.slope _ _ ord) (ho.trans (S.zlt_iff D h H.symm))

theorem Patch.anchor [Finite V] (p : Patch σ x y t c m) (r : Regular x y) (s : NoShort σ) :
    edgeAt σ x y m.anchor t = c := by
  rcases m.anchor_mem with i|i
  · obtain ⟨h,le,g⟩ := clear_before r s t
    exact (((p.before h le g).mem _).mp i).2
  · obtain ⟨h,le,g⟩ := clear_after r s t
    exact (((p.after h le g).mem _).mp i).2

theorem AtMove.centered [Finite V] (a : AtMove σ x y z t m) (r : Regular x y)
    (s : NoShort σ) : Patch σ x y t (edgeAt σ x y m.anchor t) m := by
  obtain ⟨c,p⟩ := a.patch r s
  rw [p.anchor r s]
  exact p

theorem Window.valid (w : Window σ x y t c L R) (a : AtMove σ x y z t m)
    (p : Patch σ x y t c m) : Valid σ x y z ⟨t,L,R,m⟩ :=
  ⟨a,fun h le g => w.slice g (p.before h le g),fun h le g => w.slice g (p.after h le g)⟩

theorem Valid.window [Finite V] (a : Valid σ x y z e) (r : Regular x y)
    (s : NoShort σ) :
    Window σ x y e.height (edgeAt σ x y e.move.anchor e.height) e.left e.right := by
  have p := a.action.centered r s
  obtain ⟨L,R,w⟩ := p.core.window
  have eq := a.determined (w.valid a.action p) r s rfl
  have el : e.left = L := congrArg Event.left eq
  have er : e.right = R := congrArg Event.right eq
  rw [el,er]
  exact w

namespace Signs

variable [Finite V] (S : Signs σ x y z X Y Z)
include S

theorem center_eq (a : AtMove σ x y z t m) (b : AtMove σ X Y Z u m)
    (ai : Active σ y i t) (eq : edgeAt σ x y i t = edgeAt σ x y m.anchor t) :
    edgeAt σ X Y i u = edgeAt σ X Y m.anchor u := by
  obtain ⟨h,le,g⟩ := clear_before S.source S.noShort t
  obtain ⟨h',le',g'⟩ := clear_before S.target S.noShort u
  have p := (a.centered S.source S.noShort).before h le g
  have q := (b.centered S.target S.noShort).before h' le' g'
  exact ((q.mem i).mp ((p.mem i).mpr ⟨g.active ai,eq⟩)).2

theorem window (h : Matched x y X Y t u) (a : AtMove σ x y z t m)
    (b : AtMove σ X Y Z u m)
    (w : Window σ x y t (edgeAt σ x y m.anchor t) L R) :
    Window σ X Y u (edgeAt σ X Y m.anchor u) L R := by
  refine ⟨(b.centered S.target S.noShort).core,?_,?_,w.ordL.imp (S.left h),w.ordR.imp (S.left h)⟩
  · intro i
    rw [w.memL,← S.active h]
    refine and_congr_right fun ai => ⟨fun lt => S.left h lt,fun lt => ?_⟩
    rcases lt_trichotomy (edgeAt σ x y i t) (edgeAt σ x y m.anchor t) with l|e|l
    · exact l
    · exact (lt.ne (S.center_eq a b ai e)).elim
    · exact (lt_asymm lt (S.left h l)).elim
  · intro i
    rw [w.memR,← S.active h]
    refine and_congr_right fun ai => ⟨fun lt => S.left h lt,fun lt => ?_⟩
    rcases lt_trichotomy (edgeAt σ x y m.anchor t) (edgeAt σ x y i t) with l|e|l
    · exact l
    · exact (lt.ne (S.center_eq a b ai e.symm).symm).elim
    · exact (lt_asymm lt (S.left h l)).elim

theorem valid (D : DepthSeparated σ x y z) (a : Valid σ x y z e) :
    Valid σ X Y Z (reheight σ X Y e) := by
  have b := S.action D a.action
  have h := a.action.matched S.source S.noShort X Y
  have w := S.window h a.action b (a.window S.source S.noShort)
  exact w.valid b (b.centered S.target S.noShort)

theorem trace (D : DepthSeparated σ x y z) (T : Trace σ x y z es) :
    Trace σ X Y Z (es.map (reheight σ X Y)) := by
  apply trace_of_sorted
  · apply List.pairwise_map.mpr
    apply T.increasing.imp_of_mem
    intro a b ha hb lt
    exact S.lt ((T.sound a ha).action.matched S.source S.noShort X Y)
      ((T.sound b hb).action.matched S.source S.noShort X Y) lt
  · intro e he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    exact S.valid D (T.sound e' he')
  · intro u cu
    obtain ⟨t,a,ct⟩ := S.old_critical cu
    obtain ⟨e,he,rfl⟩ := (T.complete _).mp ct
    have h := (T.sound e he).action.matched S.source S.noShort X Y
    exact ⟨reheight σ X Y e,List.mem_map.mpr ⟨e,he,rfl⟩,h.unique a S.source S.target⟩

end Signs

end LeanK6.Divisibility.LinkPosition
end

