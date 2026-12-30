/* Integer interval kernel for L2 cutoff and adaptive clipping bounds. */
#include <stdint.h>
typedef int64_t I;
enum { D=100000000, P=10000000 };
static const I S=10000000000LL;

static inline I down(I x) {
    return x/P - (x%P < 0);
}

static inline I tangent(const I *row, I v, int inside) {
    if (row[4] < 0) {
        I excess = v + row[4] + 1;
        return row[0] + (excess > 0 ? row[3]*excess/P : 0);
    }
    I gap = inside ? v-row[4] : row[4]-v;
    /* The top-k bound has zero quadratic and linear coefficients
       and uses a linear positive part on the inside. */
    if (!row[1] && !row[2])
        return row[0] + (gap > 0 ? row[3]*gap/P : 0);
    I extra = gap > 0 ? (row[3]*gap/P)*gap/P : 0;
    return row[0] + down((row[1]+down(row[2]*v))*v) + extra;
}

I clip(const I *rows, int count, int inside, I l, I h) {
    I a=S,b=S,c=0,e=0,sum=0;
    for (int j=0; j<count; ++j,rows+=5) {
        c = (c*(D-l)+l*a+D-1)/D;
        e = (e*(D-h)+h*b)/D;
        a = (a*(D-l)+D-1)/D;
        b = b*(D-h)/D;
        I low = a+c>=S ? 0 : (S-a-c)/(S/P);
        I high = (S-b-e+S/P-1)/(S/P);
        I x=tangent(rows,low,inside), y=tangent(rows,high,inside);
        sum += x<y ? x : y;
    }
    return sum;
}
