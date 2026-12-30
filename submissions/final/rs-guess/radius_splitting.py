"""Finite dimension arithmetic for RadiusSplitting.md."""
from radius_budget import CASES
from radius_occupancy import check


def bounds(t, k, B, moments, power):
    K = (t-1)*k
    assert 0 < moments < k and 1 <= power < t
    matrix = t*B-2*K-moments*(t*t//4)
    poly = sum(i*(k-1)-moments for i in range(2,power+1))
    return matrix-t*poly


def main():
    for case,t,w,coverage,target,h,s,V,D in zip(
            CASES, [1282,6001,36358], [12,7,1], [870,820,790],
            [(259,909537,138187),(292,259502,60411),(329,76207,24159)],
            [128,32,2], [2,8,16], [60928010,55758411,210076726],
            [49429111,8288993,50265137], strict=True):
        check(case,t,w,coverage,target)
        _,k,_,_ = case
        B = target[2]
        assert bounds(t,k,B,h,1) == V > 0
        assert bounds(t,k,B,1,s) == D > 0
        # minimum spread of the degrees outside the constant column
        spread = (4*B+t-2)//(t-1)
        print("spread",spread,"moments",h,V,"powers",s,D)


if __name__ == '__main__':
    main()
