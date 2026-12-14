(** * Rocq-derived textual descriptions of declared software arithmetic outcomes. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.ir Require Import FloatingSoftware.
From Kcert.Analyses.base Require Import SoftwareArithmeticSites SoftwareBinaryArithmeticSites.
Open Scope string_scope.
Definition software_site_special_values site :=
 match software_site_algorithm site with
 | SoftwareFP32ExpV2=>"canonical-NaN; exp(+infinity)=+infinity; exp(-infinity)=+0; exp(signed-zero)=1"
 | SoftwareFP32ExpApproxV1=>"canonical-NaN; exp(+infinity)=+infinity; exp(-infinity)=+0; exp(signed-zero)=1; finite input below -87 gives +0; finite input at or above 88.72283935546875 gives +infinity"
 | SoftwareFP32LogApproxV1=>"canonical-NaN; log(+infinity)=+infinity; log(signed-zero)=-infinity; log(x<0) including -infinity and negative subnormals is canonical-NaN; log(1)=+0; subnormal inputs are scaled exactly by 2^23"
 | SoftwareFP32Log1pApproxV1=>"canonical-NaN; log1p(+infinity)=+infinity; log1p(-1)=-infinity; log1p(x<-1) including -infinity is canonical-NaN; log1p(+0)=+0; log1p(-0)=-0"
 | SoftwareFP32ErfApproxV1=>"canonical-NaN; erf(+infinity)=1; erf(-infinity)=-1; erf(+0)=+0; erf(-0)=-0; |x|>=4 gives the signed 1; erf(-x)=-erf(x) exactly" end.
Definition software_binary_site_special_values (site:software_binary_site) :=
 match software_binary_site_algorithm site with SoftwareFP32DivApproxV1=>
 "NaN divisor gives canonical NaN; zero or subnormal divisor gives numerator*(+/-infinity); |divisor|>=2^125 or infinite divisor gives numerator*(+/-0); NaN products follow the strict multiplication" end.
