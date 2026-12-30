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

public import LeanK6.LinkInvariants.LinkGeometry.Flexible

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

variable [Finite C] {F : LinkApprox.Framing L} {G : LinkApprox.Framing M}

theorem lift_eq (S : Stereo) (col : C → D) (x : ∀ c t, L.curve c t = M.curve c t)
    (y : ∀ c t, F.vector c t = G.vector c t) :
    classOf (liftFrame S F) col = classOf (liftFrame S G) col :=
  class_of_eq (fun c t => congrArg S.back (x c t))
    (fun c t => by simp only [liftFrame,x c t,y c t]) col

omit [Finite C] in
theorem constant_vary [TopologicalSpace I] (L : C1Link C E3) :
    Vary (fun _ : I => L) :=
  ⟨fun c => (L.smooth c).continuous.comp continuous_snd,
    fun c => (L.smooth c).continuous_deriv_one.comp continuous_snd⟩

theorem frame_eq {F G : LinkApprox.Framing L}
    (h : ∀ c, FieldHomotopy (deriv (L.curve c)) (F.vector c) (G.vector c))
    (S : Stereo) (col : C → D) :
    classOf (liftFrame S F) col = classOf (liftFrame S G) col := by
  choose W a p e u v using h
  have f : Flexible (fun _ : unitInterval => L) (fun i c => W c i) :=
    ⟨constant_vary _,a,fun i c => p c i,fun i c => e c i⟩
  let R (i : unitInterval) := i.val*(1-i.val)
  obtain ⟨H,q,b⟩ := f.smooth (R:=R) (by unfold R;fun_prop) (by
    intro i he c
    rcases mul_eq_zero.mp he with h|h
    · have m : i = 0 := Subtype.ext h
      rw [m,u]
      exact F.smooth c
    have m : i = 1 := Subtype.ext (sub_eq_zero.mp h).symm
    rw [m,v]
    exact G.smooth c)
  refine (lift_eq (F:=H 0) (G:=F) S col (fun _ _ => rfl) ?_).symm.trans
    ((f.vary.eq q S 0 1 col).trans (lift_eq (F:=H 1) (G:=G) S col (fun _ _ => rfl) ?_))
  · intro c t
    exact (b 0 (by simp [R]) _ _).trans (congrFun (u c) t)
  intro c t
  exact (b 1 (by simp [R]) _ _).trans (congrFun (v c) t)

def kind (S : Stereo) (L : C1Link C E3) (col : C → D) : Set (Class D) :=
  {X | ∃ F : LinkApprox.Framing L, classOf (liftFrame S F) col = X}

variable {N : unitInterval → C1Link C E3} {W : unitInterval → C → ℝ → E3}

theorem Flexible.holds (h : Flexible N W) (F : LinkApprox.Framing (N 0))
    (e : ∀ c, W 0 c = F.vector c) (S : Stereo) (col : C → D) :
    classOf (liftFrame S F) col ∈ kind S (N 1) col := by
  obtain ⟨H,q,b⟩ := h.smooth continuous_subtypeVal (by
    intro i he c
    rw [show i = 0 from Subtype.ext he,e]
    exact F.smooth c)
  exact ⟨H 1,(h.vary.eq q S 1 0 col).trans (lift_eq (F:=H 0) (G:=F) S col
    (fun _ _ => rfl) fun c t => (b 0 rfl _ _).trans (congrFun (e c) t))⟩

end LeanK6.Divisibility.Geometry
end

