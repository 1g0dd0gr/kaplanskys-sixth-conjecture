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

public import LeanK6.Rigidity.AnnularTwists.Square
public import LeanK6.Rigidity.AnnularTwists.FramePush

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

namespace Secant

variable {x y z w : ℂ}

def pair (h : x ≠ y) : Conf 2 :=
  ⟨![x,y],Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ => rfl,fun e => (h e).elim⟩,
     Fin.forall_fin_two.mpr ⟨fun e => (h e.symm).elim,fun _ => rfl⟩⟩⟩

def winding (L : PlaneFamily I) (x y : ℂ) : ℤ :=
  Index.ind (fun t => L.move t x - L.move t y)

theorem stationary {L : PlaneFamily I} (hx : ∀ t, L.move t x = x)
    (hy : ∀ t, L.move t y = y) : winding L x y = 0 := by
  simp only [winding,hx,hy,Index.const]

theorem far_pair {R : ℝ} (h : 0 < R) : ∃ z w : ℂ, z ≠ w ∧ R ≤ ‖z‖ ∧ R ≤ ‖w‖ := by
  refine ⟨↑(R+1),↑R,Complex.ofReal_injective.ne (lt_add_one _).ne',?_,?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg (h.trans (lt_add_one _)).le]
    exact (lt_add_one _).le
  rw [Complex.norm_real,Real.norm_of_nonneg h.le]

variable {v v' : Conf 2} (L : PlaneFamily I) (p : Path v v')

def box (q : I × I) : ℂ :=
  L.move q.2 ((p q.1).val 0) - L.move q.2 ((p q.1).val 1)

theorem clear : Index.ClearBox (box L p) := by
  have c (i : Fin 2) : Continuous (fun q : I × I => L.move q.2 ((p q.1).val i)) :=
    L.continuous.comp (continuous_snd.prodMk ((continuous_apply i).comp
      (continuous_subtypeVal.comp (p.continuous.comp continuous_fst))))
  refine ⟨(c 0).sub (c 1),fun q => sub_ne_zero.mpr ?_⟩
  exact (L.bijective _).injective.ne ((p q.1).property.ne (by decide : (0 : Fin 2) ≠ 1))

variable {h : x ≠ y} {k : z ≠ w}

theorem square (p : Path (pair h) (pair k)) :
    winding L x y + Index.ind (fun s => box L p (s,1)) =
      Index.ind (fun s => box L p (s,0)) + winding L z w := by
  have e := Index.square (clear L p)
  simp only [box,p.source,p.target] at e
  exact e

theorem same_ends (M : PlaneFamily I)
    (e : ∀ t, t = 0 ∨ t = 1 → ∀ z, L.move t z = M.move t z)
    (h : x ≠ y) : winding L x y = winding M x y := by
  obtain ⟨R,hR,l⟩ := L.support
  obtain ⟨S,_,r⟩ := M.support
  obtain ⟨z,w,k,hz,hw⟩ := far_pair (R:=max R S) (lt_max_of_lt_left hR)
  obtain ⟨p⟩ := PathConnectedSpace.joined (pair h) (pair k)
  have a := square L p
  have b := square M p
  have eq (t : I) (ht : t = 0 ∨ t = 1) :
      (fun s => box L p (s,t)) = (fun s => box M p (s,t)) := by
    funext s
    simp only [box,e t ht]
  rw [eq 0 (Or.inl rfl),eq 1 (Or.inr rfl),
    stationary (fun t => l t z (max_le_iff.mp hz).1) (fun t => l t w (max_le_iff.mp hw).1)] at a
  rw [stationary (fun t => r t z (max_le_iff.mp hz).2) (fun t => r t w (max_le_iff.mp hw).2)] at b
  exact add_right_cancel (a.trans b.symm)

end Secant

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
