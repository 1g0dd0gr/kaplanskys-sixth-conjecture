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
public import LeanK6.LinkInvariants.ClosedBraids.BraidClosure
public import LeanK6.Rigidity.FramedBraids.Action

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Braiding Function Set Topology
open LeanK6.Divisibility.Framing (Nonvertical nonvertical_iff blackboard RegularDirection
  normalCoord normalCoord_re board_inner_board inner_E3 transverse_iff
  FieldHomotopy correction continuous_blackboard)
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open scoped unitInterval RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def vertical : E3 := WithLp.toLp 2 ![0, 0, 1]

theorem tube_frame (s : Turn) (z : ℂ) (a : ℝ) :
    tube (s, z + a * Complex.I) = tube (s, z) + a • vertical := by
  ext i
  fin_cases i <;> simp [tube, polar, vertical]

theorem vertical_ne : vertical ≠ 0 := by
  intro h
  have e := congrArg (fun d : E3 => d 2) h
  simp [vertical] at e

theorem vertical_transverse {d : E3} (hd : Nonvertical d) :
    LinearIndependent ℝ ![d, vertical] := by
  rw [linearIndependent_fin2]
  refine ⟨vertical_ne, ?_⟩
  change ∀ a : ℝ, a • vertical ≠ d
  rintro a rfl
  simp [nonvertical_iff, vertical] at hd

theorem blend_transverse {d : E3} (hd : Nonvertical d) (u : ℝ) :
    LinearIndependent ℝ ![d, blend vertical (blackboard d) u] := by
  by_cases h : u = 0
  · rw [h, blend_zero]
    exact vertical_transverse hd
  have he : ⟪blackboard d, vertical⟫ = 0 := by simp [inner_E3, blackboard, vertical]
  rw [transverse_iff hd]
  intro hz
  apply h
  have hx := congrArg Complex.re hz
  rw [normalCoord_re, blend, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    he, board_inner_board, mul_zero, zero_add, mul_div_cancel_right₀ _ hd.ne] at hx
  exact hx

theorem frame_homotopy {D : ℝ → E3} (h : RegularDirection D) :
    FieldHomotopy D (fun _ => vertical) (blackboard ∘ D) := by
  refine ⟨fun u t => blend vertical (blackboard (D t)) u.val, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      continuous_const).add ((continuous_subtypeVal.comp continuous_fst).smul
        (continuous_blackboard.comp (h.continuous.comp continuous_snd)))
  · intro u t
    simp only [h.periodic t]
  · intro u t
    exact blend_transverse (h.nonvertical t) _
  · funext t
    exact blend_zero _ _
  · funext t
    exact blend_one _ _

theorem frame_correction {g : Perm m} {b : Travel g} (hb : Smooth b) (c : Component g) :
    correction (deriv (circuit b c)) (fun _ => vertical) = 0 :=
  ((frame_homotopy (regular_circuit hb c)).correction_eq (regular_circuit hb c)).trans
    (correction_zero hb c)

variable {C : Type} {p : List C}

def framedTravel (u : Script p p) : Path (startPoint p.length)
    ((deck p).move ⟨endsAt (code u), code_colored u⟩ (startPoint p.length)) :=
  (scan (code u)).prod (Path.refl (Torus.base (Fin p.length)))

theorem framedTravel_frame (u : Script p p) (t : I) (i : Fin p.length) (a : ℝ) :
    tube ((t.val : Turn), (framedTravel u t).1.val i + a * ((framedTravel u t).2 i).val) =
      strandPoint (scan (code u)) t i + a • vertical :=
  tube_frame _ _ a

theorem framedTravel_field (S : Stereo) (u : Script p p) (c : Pieces u) :
    FieldHomotopy
      (deriv (((geometric S u).project S (avoids S (smooth_scan (code u)))).curve c))
      (fun _ => vertical)
      (((framing S u).project S (avoids S (smooth_scan (code u)))).vector c) := by
  unfold framing geometric
  rw [projected_curve, projected_vector]
  exact frame_homotopy (regular_circuit (smooth_scan (code u)) c)

def framedLoop (u : Script p p) : Γ p :=
  PathClasses.loop (closeFrame p ⟨_, code_colored u⟩ (framedTravel u))

theorem framedLoop_eq (u : Script p p) : framedLoop u = braid p u.braid := by
  rw [← geometric_artin u]
  change _ = push (constantFrames_cont p) (base p) ((artin p).symm (artin p (loopClass u)))
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem framedTrack (u : Script p p) :
    (deck p).track (startPoint p.length) (framedLoop u) =
      ⟨endsAt (code u), code_colored u⟩ := by
  exact ((deck p).track_iff _ (closeFrame p ⟨_, code_colored u⟩ (framedTravel u)) _).mpr
    ⟨framedTravel u, fun _ => rfl⟩

theorem framedOperator {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (θ : C → kˣ) (ρ : DiskBraids.colored p →* Module.End k V) (u : Script p p) :
    framedAction p θ ρ (framedLoop u) = ρ u.braid := by
  rw [framedLoop_eq, framedAction_braid]

end LeanK6.Divisibility.SpatialBraid
end

