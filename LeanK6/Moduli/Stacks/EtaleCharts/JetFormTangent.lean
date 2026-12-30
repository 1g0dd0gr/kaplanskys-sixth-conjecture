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

public import LeanK6.Moduli.Stacks.EtaleCharts.Differential
public import LeanK6.Moduli.Stacks.EtaleCharts.Formal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic
open CategoryTheory Filter Topology Metric
open scoped ContDiff

section Curve

variable {X Y : Affine} {n : ℕ} {x : X.C} (c : CoordSpace n → X.C)
    (hc : c 0 = x) (hd : DifferentiableAt ℂ (fun z => (c z).val) 0)

include hc hd in
theorem Affine.tangent_curve (w : CoordSpace n) :
    fderiv ℂ (fun z => (c z).val) 0 w ∈ X.tangent x := by
  intro j
  rw [← PolynomialData.derivative]
  have eq : PolynomialData.value (X.eqn j) ∘ (fun z => (c z).val) =
      Function.const (CoordSpace n) (0 : ℂ) :=
    funext fun z => (c z).property j
  have t := fderiv_comp (𝕜 := ℂ) (f := fun z => (c z).val) 0
    (PolynomialData.diff (X.eqn j) _) hd
  rw [eq,fderiv_const,hc] at t
  exact DFunLike.congr_fun t.symm w

include hc hd in
theorem Regular.jacobian_curve (f : Regular X Y) (w : CoordSpace n) :
    f.jacobian x.val (fderiv ℂ (fun z => (c z).val) 0 w) =
      fderiv ℂ (fun z => (f.map (c z)).val) 0 w := by
  have e := fderiv_comp (𝕜 := ℂ) (f := fun z => (c z).val) 0
    (f.contDiff.differentiable (by simp) _) hd
  rw [hc] at e
  change _ = fderiv ℂ (f.ambient ∘ (fun z => (c z).val)) 0 w
  rw [e,ContinuousLinearMap.comp_apply,f.derivative]

end Curve

namespace Presentation.LinearCharts

variable {P : Presentation} (L : P.LinearCharts) {x y : P.Obj} (a : x ⟶ y)

theorem jet_move (v w : P.V) (r : P.R.Pt (DualNumber ℂ))
    (hr : Affine.push Formal.π r = P.raw a)
    (hs : P.s.app r = (L.jetEquiv x v).val) (ht : P.t.app r = (L.jetEquiv y w).val) :
    fderiv ℂ (move L.c (P.point x) (P.point y) (P.raw a)) 0 w = v := by
  let p := P.point x
  let q := P.point y
  let b := P.raw a
  let γ : P.V → P.R.C := fun z => P.sectionAt b ((L.c q).e z)
  let φ := move L.c p q b
  have hsb : P.s.map b = (L.c p).e 0 := (P.raw_s a).trans (L.c p).centre.symm
  have htb : P.t.map b = (L.c q).e 0 := (P.raw_t a).trans (L.c q).centre.symm
  have h : Inside L.c p q b 0 := through L.c (L.c p).source (L.c q).source hsb htb
  have hφ : φ 0 = 0 := move_point L.c (L.c p).source hsb htb
  have hγ : γ 0 = b := by
    unfold γ
    rw [← htb,P.sectionAt_self]
  have dγ : DifferentiableAt ℂ (fun z => (γ z).val) 0 :=
    h.section_hol.differentiableAt (by simp)
  let u := fderiv ℂ (fun z => (γ z).val) 0 w
  have htγ : P.t.jacobian b.val u = (L.tangentEquiv y w).val := by
    have e : (fun z => (P.t.map (γ z)).val) =ᶠ[𝓝 0] (fun z => ((L.c q).e z).val) :=
      h.nearby.mono fun _ hz => congrArg Subtype.val hz.hits
    exact (P.t.jacobian_curve γ hγ dγ w).trans (DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℂ)) w)
  have hsγ : P.s.jacobian b.val u = (L.tangentEquiv x (fderiv ℂ φ 0 w)).val := by
    have e : (fun z => (P.s.map (γ z)).val) =ᶠ[𝓝 0] (fun z => ((L.c p).e z).val) ∘ φ :=
      h.nearby.mono fun _ hz => congrArg Subtype.val hz.read_move.symm
    have d := fderiv_comp (𝕜 := ℂ) (f := φ) (g := fun z => ((L.c p).e z).val) 0
      (by rw [hφ]; exact ((L.c p).analytic (L.c p).source).differentiableAt (by simp))
      (h.hol.differentiableAt (by simp))
    rw [hφ] at d
    exact (P.s.jacobian_curve γ hγ dγ w).trans
      (DFunLike.congr_fun ((e.fderiv_eq (𝕜 := ℂ)).trans d) w)
  have hu : u = Affine.velocity r := by
    apply (P.target b).injOn (Affine.tangent_curve γ hγ dγ w) (Affine.velocity_mem_of b r hr)
    have he := P.t.velocity_app r
    rw [hr,ht] at he
    exact htγ.trans he
  have he := P.s.velocity_app r
  rw [hr,hs] at he
  rw [hu] at hsγ
  exact (L.tangentEquiv x).injective (Subtype.ext (hsγ.symm.trans he.symm))

end Presentation.LinearCharts

end LeanK6.Divisibility.Algebraic
end
