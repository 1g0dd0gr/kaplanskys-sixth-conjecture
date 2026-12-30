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

public import LeanK6.SphereIntegrality.IntegralModels.BoundedFamily
public import LeanK6.SphereIntegrality.IntegralModels.LocalTrace

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Matrix

set_option autoImplicit false
set_option maxHeartbeats 220000

variable {Γ K R ι α : Type*} [Group Γ] [NormedField K] [CommRing R] [Algebra K R]
  [Fintype ι] [DecidableEq ι]

structure Approximation (D : Detector K R) (l : Filter α)
    (A : Γ →* Matrix ι ι K) (t : Set Γ) where
  Y : Γ → α → Matrix ι ι R
  eval : ∀ g j k, Tendsto (fun i => D.ev (Y g i j k)) l (𝓝 (A g j k))
  bd : ∀ g j k, ∃ C : ℝ, ∀ᶠ i in l, D.v (Y g i j k) ≤ C
  one : ∀ j k, Tendsto (fun i => D.v (Y 1 i j k - (1 : Matrix ι ι R) j k)) l (𝓝 0)
  mul : ∀ g h j k, Tendsto (fun i => D.v (Y (g*h) i j k - (Y g i * Y h i) j k)) l (𝓝 0)
  power : ∀ g ∈ t, ∃ n : ℕ, 0 < n ∧ A (g^n) = 1 ∧
    ∀ j k, Tendsto (fun i => D.v (Y (g^n) i j k - (1 : Matrix ι ι R) j k)) l (𝓝 0)

namespace Approximation
variable {D : Detector K R} {l : Filter α} {A : Γ →* Matrix ι ι K} {t : Set Γ}
  (F : Approximation D l A t)

def lift (g : Γ) : Matrix ι ι (D.bounded l) :=
  Matrix.of fun j k => ⟨(A g j k, fun i => F.Y g i j k),F.eval g j k,F.bd g j k⟩

theorem lift_first (g : Γ) : (F.lift g).map (D.first l) = A g := rfl

theorem lift_index (g : Γ) (i : α) :
    (F.lift g).map (D.atIndex l i) = F.Y g i := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem eq_cls (U V : Matrix ι ι (D.bounded l))
    (h : U.map (D.first l) = V.map (D.first l))
    (v : ∀ j k, Tendsto (fun i => D.v
      (U.map (D.atIndex l i) j k - V.map (D.atIndex l i) j k)) l (𝓝 0)) :
    U.map (D.cls l) = V.map (D.cls l) := by
  ext j k
  exact D.cls_eq l _ _ (congrArg (fun T : Matrix ι ι K => T j k) h) (v j k)

theorem lift_one {g : Γ} (hg : A g = 1)
    (v : ∀ j k, Tendsto (fun i => D.v (F.Y g i j k - (1 : Matrix ι ι R) j k)) l (𝓝 0)) :
    (F.lift g).map (D.cls l) = 1 := by
  rw [← Matrix.map_one (D.cls l) (map_zero _) (map_one _)]
  apply eq_cls
  · rw [lift_first,hg,Matrix.map_one _ (map_zero _) (map_one _)]
  · simpa only [lift_index, Matrix.map_one _ (map_zero _) (map_one _)] using v

def representation : Γ →* Matrix ι ι (D.RingAt l) where
  toFun g := (F.lift g).map (D.cls l)
  map_one' := F.lift_one (map_one A) F.one
  map_mul' g h := by
    rw [← Matrix.map_mul]
    apply eq_cls
    · rw [Matrix.map_mul,lift_first,lift_first,lift_first,_root_.map_mul]
    · simpa only [Matrix.map_mul,lift_index] using F.mul g h

theorem rep_specialise (g : Γ) : (F.representation g).map (D.aug l) = A g := by
  ext j k
  exact (D.aug_cls l (F.lift g j k)).trans (congrArg (fun T : Matrix ι ι K => T j k) (F.lift_first g))

theorem trace_map {B : Type*} [CommRing B] [Algebra K B] (f : D.bounded l →ₐ[K] B) (g : Γ) :
    f ((F.lift g).trace - algebraMap K (D.bounded l) (A g).trace) =
      ((F.lift g).map f).trace - algebraMap K B (A g).trace := by
  simp [Matrix.trace]

theorem descend {S B : Type*} [CommRing S] [Algebra K S] [CommRing B] [Algebra K B]
    [Group.FG Γ] (rigid : MatrixRigid A t) (g : Γ) (e : S →ₐ[K] K)
    (f : B →ₐ[K] S) (P : B → Prop)
    (cancel : ∀ (d : S), e d = 1 → ∀ x, d * f x = 0 → P x)
    (V : Γ → Matrix ι ι B) (Y : Γ →* Matrix ι ι S)
    (rep : ∀ w, Y w = (V w).map f)
    (hy : ∀ w, (Y w).map e = A w)
    (ht : ∀ w ∈ t, ∃ n : ℕ, 0 < n ∧ Y (w^n) = 1) :
    P ((V g).trace - algebraMap K B (A g).trace) := by
  obtain ⟨d,hd,hd'⟩ := family_trace e A Y rigid hy ht
  apply cancel d hd
  simpa only [rep, Matrix.trace,map_sub,map_sum,Matrix.diag_apply,Matrix.map_apply,AlgHom.commutes] using hd' g

theorem rep_power (w : Γ) (hw : w ∈ t) :
    ∃ n : ℕ, 0 < n ∧ F.representation (w^n) = 1 := by
  obtain ⟨n,hn,h,v⟩ := F.power w hw
  exact ⟨n,hn,F.lift_one h v⟩

theorem rep_def (w : Γ) :
    F.representation w = (F.lift w).map (D.cls l) := rfl

theorem raw_limit [Group.FG Γ] (rigid : MatrixRigid A t) (g : Γ) :
    Tendsto (fun i => D.v (D.atIndex l i
      ((F.lift g).trace - algebraMap K (D.bounded l) (A g).trace))) l (𝓝 0) :=
  descend (S := D.RingAt l) (B := ↥(D.bounded l)) rigid g (D.aug l) (D.cls l)
    (fun x => Tendsto (fun i => D.v (D.atIndex l i x)) l (𝓝 0))
    (fun d => D.cancel l (d := d)) F.lift F.representation F.rep_def F.rep_specialise F.rep_power

theorem trace_tendsto [Group.FG Γ] (rigid : MatrixRigid A t) (g : Γ) :
    Tendsto (fun i => D.v ((F.Y g i).trace - algebraMap K R (A g).trace)) l (𝓝 0) := by
  refine (F.raw_limit rigid g).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg D.v ((F.trace_map (D.atIndex l i) g).trans
    (congrArg (fun M : Matrix ι ι R => M.trace - algebraMap K R (A g).trace) (F.lift_index g i)))

theorem trace_bound [Group.FG Γ] [l.NeBot] (rigid : MatrixRigid A t) (g : Γ)
    (coeff : R →ₗ[K] K) (hc : ∀ r, ‖coeff r‖ ≤ D.v r) (h1 : coeff 1 = 1)
    (b : α → ℝ) (hb : Tendsto b l (𝓝 1))
    (h : ∀ᶠ i in l, ‖coeff (F.Y g i).trace‖ ≤ b i) : ‖(A g).trace‖ ≤ 1 := by
  have ha (k : K) : coeff (algebraMap K R k) = k := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,smul_eq_mul,mul_one]
  have c : Tendsto (fun i => coeff (F.Y g i).trace) l (𝓝 (A g).trace) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (F.trace_tendsto rigid g) (fun _ => norm_nonneg _) (fun i => ?_)
    simpa only [map_sub,ha] using hc ((F.Y g i).trace - algebraMap K R (A g).trace)
  exact le_of_tendsto_of_tendsto c.norm hb h

end Approximation
end SphereIntegrality
end
